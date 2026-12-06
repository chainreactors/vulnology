import Vulnology.CWE.TemporaryPermissionsFileWorld
import Vulnology.Theories.ExceptStateInvariantProperties
import Vulnology.CWE.TemporaryPermissionsDiscoveryProperties
import Vulnology.CWE.TemporaryPermissionsReadProperties
import Vulnology.CWE.TemporaryPermissionsAcquisitionProperties
import Vulnology.CWE.FileInformationOpenProperties

/-! All original outcomes of probes, handle reads, handle listings and opens
retain the file world used by resource validation. Handles, traces and frames
may change. Principal identity and historical snapshot identity are independent
properties. No replacement evaluator or successful-outcome assumption is used. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- A neutral update may still change handles, trace, roles and frame history. -/
theorem file_world_neutral_update_preserves_file_world
    (origin : State) (update : State → State)
    (same : ∀ state, SameFileWorld state (update state)) :
    ExceptState.Preserves (SameFileWorld origin) (modify update : Action Unit) := by
  apply ExceptState.preserves_modify
  intro before valid
  exact valid.trans (same before)

theorem recording_effect_preserves_file_world (origin : State) (effect : Effect) :
    ExceptState.Preserves (SameFileWorld origin) (emit effect) := by
  intro before valid
  rw [recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]
  exact valid

private theorem path_lookup_preserves_file_world (origin : State)
    (path : FileInformationRuntime.Path) :
    ExceptState.Preserves (SameFileWorld origin) (atPath path) := by
  unfold atPath
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  exact ExceptState.preserves_lift _ _

private theorem held_lookup_preserves_file_world (origin : State) (number : Nat) :
    ExceptState.Preserves (SameFileWorld origin) (heldResource number) := by
  unfold heldResource
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun held => ?_)
  exact ExceptState.preserves_pure _ _

private theorem read_observation_preserves_file_world (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (SameFileWorld origin) (observeRead operation observation) := by
  intro before valid
  rcases read_observation_returns_the_original_failure_or_one_checked_exposure
    operation observation before with ⟨reason, failed⟩ | ⟨frame, _, _, _, _, emitted⟩
  · rw [failed]
    exact valid
  · rw [emitted]
    exact valid

private theorem discovery_observation_preserves_file_world (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (SameFileWorld origin) (observeDiscovery operation observation) := by
  intro before valid
  have extension := discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
    operation observation before
  exact valid.trans (same_snapshot_retains_original_file_world before _ extension.1)

private theorem acquisition_observation_preserves_file_world (origin : State)
    (file : Resource) (creation acquisition : Nat) :
    ExceptState.Preserves (SameFileWorld origin)
      (observeAcquisition file creation acquisition) := by
  intro before valid
  have extension := acquisition_retains_the_original_snapshot_and_only_appends_checked_configurations
    file creation acquisition before
  exact valid.trans (same_snapshot_retains_original_file_world before _ extension.1)

private theorem retained_read_preserves_file_world (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (SameFileWorld origin) (retainRead operationOrigin observation) := by
  unfold retainRead
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact file_world_neutral_update_preserves_file_world origin _ (fun _ => rfl)
  · exact recording_effect_preserves_file_world _ _

private theorem retained_listing_preserves_file_world (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (SameFileWorld origin) (retainListing operationOrigin observation) := by
  unfold retainListing
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact file_world_neutral_update_preserves_file_world origin _ (fun _ => rfl)
  · exact recording_effect_preserves_file_world _ _

private theorem discovery_probe_preserves_file_world (origin : State) (directory : Resource) :
    ExceptState.Preserves (SameFileWorld origin) (probeDiscovery directory) := by
  unfold probeDiscovery
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observer => ?_)
  split
  · refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_file_world _ _) (fun _ => ?_)
    exact ExceptState.preserves_pure _ _
  · exact ExceptState.preserves_throw _ _
  · refine ExceptState.preserves_bind _ _ _ (retained_listing_preserves_file_world _ _ _) (fun operation => ?_)
    exact discovery_observation_preserves_file_world _ _ _

private theorem read_probe_preserves_file_world (origin : State) (file : Resource) :
    ExceptState.Preserves (SameFileWorld origin) (probeRead file) := by
  unfold probeRead
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observer => ?_)
  split
  · refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_file_world _ _) (fun _ => ?_)
    exact ExceptState.preserves_pure _ _
  · exact ExceptState.preserves_throw _ _
  · refine ExceptState.preserves_bind _ _ _ (retained_read_preserves_file_world _ _ _) (fun operation => ?_)
    exact read_observation_preserves_file_world _ _ _

private theorem original_read_preserves_file_world (origin : State) (number : Nat) :
    ExceptState.Preserves (SameFileWorld origin) (readHandle number) := by
  unfold readHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_file_world _ _) (fun file => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_read_preserves_file_world _ _ _) (fun operation => ?_)
  exact read_observation_preserves_file_world _ _ _

private theorem original_list_preserves_file_world (origin : State) (number : Nat) :
    ExceptState.Preserves (SameFileWorld origin) (listHandle number) := by
  unfold listHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_file_world _ _) (fun directory => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · split
    · exact ExceptState.preserves_throw _ _
    · exact ExceptState.preserves_pure _ _
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_listing_preserves_file_world _ _ _) (fun operation => ?_)
  exact discovery_observation_preserves_file_world _ _ _

private theorem file_world_from_preservation (before : State) (operation : Action Value)
    (preserved : ExceptState.Preserves (SameFileWorld before) operation) :
    SameFileWorld before (StateT.run (ExceptT.run operation) before).2 := by
  exact preserved before (SameFileWorld.refl before)

private theorem original_store_replacement_preserves_file_world
    (origin : State) (files : FileInformationRuntime.State)
    (same : files.store = origin.files.store) :
    ExceptState.Preserves (SameFileWorld origin)
      (modify fun current => {current with files} : Action Unit) := by
  apply ExceptState.preserves_modify
  intro current valid
  have originalStore : current.files.store = origin.files.store :=
    congrArg (fun world : FileWorld => world.2.1) valid
  change (current.environment, files.store, current.version) = origin.fileWorld
  rw [same, ← originalStore]
  exact valid

theorem probe_discovery_retains_original_file_world (directory : Resource) (before : State) :
    SameFileWorld before (StateT.run (ExceptT.run (probeDiscovery directory)) before).2 := by
  exact file_world_from_preservation before _ (discovery_probe_preserves_file_world before directory)

theorem probe_read_retains_original_file_world (file : Resource) (before : State) :
    SameFileWorld before (StateT.run (ExceptT.run (probeRead file)) before).2 := by
  exact file_world_from_preservation before _ (read_probe_preserves_file_world before file)

theorem read_handle_retains_original_file_world (number : Nat) (before : State) :
    SameFileWorld before (StateT.run (ExceptT.run (readHandle number)) before).2 := by
  exact file_world_from_preservation before _ (original_read_preserves_file_world before number)

theorem list_handle_retains_original_file_world (number : Nat) (before : State) :
    SameFileWorld before (StateT.run (ExceptT.run (listHandle number)) before).2 := by
  exact file_world_from_preservation before _ (original_list_preserves_file_world before number)

/-- Fix the real captured state before composition. At the lower open boundary,
the success case uses its complete original step equation to retain Store; its
failure case runs no files update. The remainder is the original continuation. -/
theorem open_resource_retains_original_file_world
    (path : FileInformationRuntime.Path) (number : Nat) (intent : OpenIntent) (before : State) :
    SameFileWorld before
      (StateT.run (ExceptT.run (openResource path number intent)) before).2 := by
  unfold openResource
  rw [ExceptState.run_bind, ExceptState.run_get]
  dsimp only
  apply file_world_from_preservation
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_file_world _ _) (fun resource => ?_)
  split
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun creation => ?_)
  rotate_left
  split
  · intro current valid
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact valid
  · intro current valid
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact valid
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun receipt => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun creation => ?_)
  all_goals
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
    refine ExceptState.preserves_bind _ _ _ ?_ (fun permissions => ?_)
    · apply ExceptState.preserves_mapM
      intro action
      refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun permission => ?_)
      refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
      exact ExceptState.preserves_pure _ _
    dsimp only
    cases lower : FileInformationRuntime.step false
      (openPolicy before.environment before.actor resource.path
        (permissions.all TemporaryPermissionsRuntime.PermissionObservation.granted))
      before.actor before.files (.open path number) with
    | error reason =>
        intro current valid
        simp only [lower, fileChecked, checkedScope, TemporaryPermissionsRuntime.fromFile,
          Except.mapError, ExceptState.run_bind, ExceptState.run_lift]
        exact valid
    | ok files =>
        have sameStore := FileInformationRuntime.successful_open_step_retains_original_store
          _ before.actor before.files files path number lower
        simp only [lower, fileChecked, checkedScope, TemporaryPermissionsRuntime.fromFile,
          Except.mapError]
        change ExceptState.Preserves (SameFileWorld before)
          ((pure files : Action FileInformationRuntime.State) >>= _)
        rw [pure_bind]
        refine ExceptState.preserves_bind _ _ _
          (original_store_replacement_preserves_file_world before files sameStore) (fun _ => ?_)
        refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun handle => ?_)
        dsimp only
        rw [ExceptState.if_bind]
        refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
        · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
        refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_file_world _ _) (fun acquisition => ?_)
        cases creation with
        | none => exact ExceptState.preserves_pure _ _
        | some frame => exact acquisition_observation_preserves_file_world _ _ _ _

end CWE.TemporaryFileExecution
