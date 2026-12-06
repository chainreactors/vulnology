import Vulnology.CWE.TemporaryPermissionsReadProperties
import Vulnology.CWE.TemporaryPermissionsDiscoveryProperties
import Vulnology.CWE.TemporaryPermissionsFrameProperties

/-! Original queries and observers retain frames and append no creation effects. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

theorem path_lookup_preserves_frames (allowed : Frame → Prop)
    (origin : State) (path : FileInformationRuntime.Path) :
    ExceptState.Preserves (FrameExtension allowed origin) (atPath path) := by
  unfold atPath
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  exact ExceptState.preserves_lift _ _

theorem held_lookup_preserves_frames (allowed : Frame → Prop)
    (origin : State) (number : Nat) :
    ExceptState.Preserves (FrameExtension allowed origin) (heldResource number) := by
  unfold heldResource
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun held => ?_)
  exact ExceptState.preserves_pure _ _

theorem read_observation_appends_no_creation (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeRead operation observation) := by
  intro before earlier
  rcases read_observation_returns_the_original_failure_or_one_checked_exposure
    operation observation before with ⟨reason, failed⟩ | ⟨frame, _, _, _, emission, emitted⟩
  · rw [failed]
    exact earlier
  · rw [emitted]
    apply earlier.trans
    refine ⟨[frame], rfl, ?_⟩
    intro selected member
    have same := List.mem_singleton.mp member
    subst selected
    rcases emission with ⟨_, _, _, _, _, _, _, _, _, exposed⟩
    intro creator group file directory mode created
    rw [exposed] at created
    cases created

theorem discovery_observation_appends_no_creation (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeDiscovery operation observation) := by
  intro before earlier
  obtain ⟨_, _, suffix, frames, _, emissions⟩ :=
    discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
      operation observation before
  apply earlier.trans
  refine ⟨suffix, frames, ?_⟩
  intro frame member
  obtain ⟨_, _, receipt, _, emission⟩ := emissions frame member
  rcases emission with ⟨_, _, _, _, _, _, _, exposed⟩
  intro creator group file directory mode created
  rw [exposed] at created
  cases created

private theorem acquisition_check_appends_no_creation (origin : State)
    (environment : Environment) (observer : Nat) (file : Resource)
    (creation acquisition : Nat) (action : ModeAction) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeAcquisitionAction environment observer file creation acquisition action) := by
  unfold observeAcquisitionAction
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun permission => ?_)
  apply ExceptState.preserves_if
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun intended => ?_)
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ExceptState.preserves_pure _ _)
  exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])

theorem acquisition_observation_appends_no_creation (origin : State)
    (file : Resource) (creation acquisition : Nat) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (observeAcquisition file creation acquisition) := by
  unfold observeAcquisition
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observer => ?_)
  rw [ExceptState.forIn_yield_eq_forM]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ExceptState.preserves_pure _ _)
  apply ExceptState.preserves_forM
  intro action
  exact acquisition_check_appends_no_creation origin state.environment observer file creation acquisition action

theorem retained_read_appends_no_creation (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (retainRead operationOrigin observation) := by
  unfold retainRead
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
  · exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])

theorem retained_listing_appends_no_creation (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin)
      (retainListing operationOrigin observation) := by
  unfold retainListing
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
  · exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])

end CWE.TemporaryFileExecution
