import Vulnology.CWE.TemporaryPermissionsFrameProperties
import Vulnology.CWE.TemporaryPermissionsDiscoveryProperties
import Vulnology.CWE.TemporaryPermissionsReadProperties

/-! Every outcome of the original read/list probes preserves the original
frame prefix and appends no creation receipt. Their real files.trace changes
and errors remain unconstrained by the frame-only extension contract. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private theorem exposed_frame_is_not_created (frame : Frame) (decision : ExposureDecision)
    (exposed : frame.effect = .exposed decision) : NoCreatedFrame frame := by
  intro creator group file directory mode created
  rw [exposed] at created
  cases created

private theorem discovery_observation_preserves_noncreation_extension
    (origin : State) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeDiscovery operationFrame observation) := by
  intro before valid
  obtain ⟨_, _, suffix, appended, _, onlyExposures⟩ :=
    discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
      operationFrame observation before
  apply valid.trans
  refine ⟨suffix, appended, ?_⟩
  intro frame member
  obtain ⟨_, _, receipt, _, emission⟩ := onlyExposures frame member
  rcases emission with ⟨file, intended, _, _, _, _, _, exposed⟩
  exact exposed_frame_is_not_created frame _ exposed

private theorem read_observation_preserves_noncreation_extension
    (origin : State) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeRead operationFrame observation) := by
  intro before valid
  have classified :=
    read_observation_returns_the_original_failure_or_one_checked_exposure
      operationFrame observation before
  rcases classified with ⟨reason, failed⟩ |
    ⟨frame, _, _, _, emission, emitted⟩
  · rw [failed]
    exact valid
  · rw [emitted]
    apply valid.trans
    refine ⟨[frame], rfl, ?_⟩
    intro selected member
    have same := List.mem_singleton.mp member
    subst selected
    rcases emission with ⟨receipt, parent, permission, intended, _, _, _, _, _, exposed⟩
    exact exposed_frame_is_not_created frame _ exposed

private theorem retained_listing_preserves_noncreation_extension
    (origin : State) (operationOrigin : OperationOrigin)
    (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (retainListing operationOrigin observation) := by
  unfold retainListing
  apply ExceptState.preserves_bind
  · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
  · intro _
    exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])

private theorem retained_read_preserves_noncreation_extension
    (origin : State) (operationOrigin : OperationOrigin)
    (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (retainRead operationOrigin observation) := by
  unfold retainRead
  apply ExceptState.preserves_bind
  · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
  · intro _
    exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])

private theorem probe_discovery_preserves_noncreation_extension
    (origin : State) (directory : Resource) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin) (probeDiscovery directory) := by
  unfold probeDiscovery
  apply ExceptState.preserves_bind
  · exact ExceptState.preserves_get _
  · intro state
    apply ExceptState.preserves_bind
    · exact ExceptState.preserves_lift _ _
    · intro observer
      split
      · apply ExceptState.preserves_bind
        · exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])
        · intro _
          exact ExceptState.preserves_pure _ _
      · exact ExceptState.preserves_throw _ _
      · apply ExceptState.preserves_bind
        · exact retained_listing_preserves_noncreation_extension _ _ _
        · intro operationFrame
          exact discovery_observation_preserves_noncreation_extension _ _ _

private theorem probe_read_preserves_noncreation_extension
    (origin : State) (file : Resource) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin) (probeRead file) := by
  unfold probeRead
  apply ExceptState.preserves_bind
  · exact ExceptState.preserves_get _
  · intro state
    apply ExceptState.preserves_bind
    · exact ExceptState.preserves_lift _ _
    · intro observer
      split
      · apply ExceptState.preserves_bind
        · exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])
        · intro _
          exact ExceptState.preserves_pure _ _
      · exact ExceptState.preserves_throw _ _
      · apply ExceptState.preserves_bind
        · exact retained_read_preserves_noncreation_extension _ _ _
        · intro operationFrame
          exact read_observation_preserves_noncreation_extension _ _ _

/-- Every original return, including a retained observation failure, keeps the
complete initial frame prefix and appends no created frame. -/
theorem probe_discovery_only_appends_noncreation_frames
    (directory : Resource) (before : State) :
    FrameExtension NoCreatedFrame before
      (StateT.run (ExceptT.run (probeDiscovery directory)) before).2 := by
  exact probe_discovery_preserves_noncreation_extension before directory before
    (FrameExtension.refl NoCreatedFrame before)

/-- The same all-outcome rule applies to the original lower file-read probe.
Its actual read trace is retained even when the later exposure check fails. -/
theorem probe_read_only_appends_noncreation_frames
    (file : Resource) (before : State) :
    FrameExtension NoCreatedFrame before
      (StateT.run (ExceptT.run (probeRead file)) before).2 := by
  exact probe_read_preserves_noncreation_extension before file before
    (FrameExtension.refl NoCreatedFrame before)

end CWE.TemporaryFileExecution
