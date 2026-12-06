import Vulnology.CWE.TemporaryPermissionsFrameMembershipProperties
import Vulnology.CWE.TemporaryPermissionsObserverFrameProperties
import Vulnology.CWE.TemporaryPermissionsProbeProperties
import Vulnology.CWE.TemporaryPermissionsExecutionStages

/-! Original commands retain frame prefixes and isolate creation effects. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private theorem original_open_appends_no_creation (origin : State)
    (path : FileInformationRuntime.Path) (number : Nat) (intent : OpenIntent) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin) (openResource path number intent) := by
  unfold openResource
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_frames _ _ _) (fun resource => ?_)
  split
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun creation => ?_)
  rotate_left
  split
  · intro before earlier
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact earlier
  · intro before earlier
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact earlier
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
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun files => ?_)
    refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
    · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun handle => ?_)
    dsimp only
    rw [ExceptState.if_bind]
    refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
    · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
    refine ExceptState.preserves_bind _ _ _ ?_ (fun acquisition => ?_)
    · exact recording_allowed_effect_preserves_frame_extension _ _ _ (by simp [NoCreatedFrame])
    cases creation with
    | none => exact ExceptState.preserves_pure _ _
    | some frame => exact acquisition_observation_appends_no_creation _ _ _ _

private theorem original_read_appends_no_creation (origin : State) (number : Nat) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin) (readHandle number) := by
  unfold readHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_frames _ _ _) (fun file => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_read_appends_no_creation _ _ _) (fun operation => ?_)
  exact read_observation_appends_no_creation _ _ _

private theorem original_list_appends_no_creation (origin : State) (number : Nat) :
    ExceptState.Preserves (FrameExtension NoCreatedFrame origin) (listHandle number) := by
  unfold listHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_frames _ _ _) (fun directory => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · split
    · exact ExceptState.preserves_throw _ _
    · exact ExceptState.preserves_pure _ _
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_listing_appends_no_creation _ _ _) (fun operation => ?_)
  exact discovery_observation_appends_no_creation _ _ _

theorem noncreation_command_appends_no_creation (next : Command)
    (noncreation : next.kind ≠ .create) (before : State) :
    FrameExtension NoCreatedFrame before
      (StateT.run (ExceptT.run
        (canonicalCommand .requireIntendedTemporaryAuthority next)) before).2 := by
  have preserved : ExceptState.Preserves (FrameExtension NoCreatedFrame before)
      (canonicalCommand .requireIntendedTemporaryAuthority next) := by
    cases next with
    | create input => exact False.elim (noncreation rfl)
    | «open» path number intent => exact original_open_appends_no_creation _ path number intent
    | read number => exact original_read_appends_no_creation _ number
    | list number => exact original_list_appends_no_creation _ number
  exact preserved before (FrameExtension.refl _ before)

theorem admitted_creation_retains_frame_prefix (origin : State) (input : Creation) :
    ExceptState.Preserves (FrameExtension (fun _ => True) origin) (admittedCreate input) := by
  unfold admittedCreate createWithAdmission
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun creator => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_frames _ _ _) (fun parent => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun scheme => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun mode => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun group => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun search => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun write => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · intro before earlier
    have extension := admission_preserves_all_original_execution_data_and_appends_only_prospective_records
      input ⟨creator, group, parent, mode, scheme, write⟩ before
    rcases extension with ⟨_, _, suffix, frames, _⟩
    exact earlier.trans ⟨suffix, frames, fun _ _ => True.intro⟩
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun next => ?_)
  dsimp only
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact frame_neutral_update_preserves_frame_extension _ _ _ (fun _ => rfl)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_frames _ _ _) (fun file => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_frames _ _ _) (fun directory => ?_)
  dsimp only
  rw [ExceptState.if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact recording_allowed_effect_preserves_frame_extension _ _ _ (fun _ _ _ => True.intro)
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · intro before earlier
    exact earlier.trans (frame_extension_weaken
      (probe_discovery_only_appends_noncreation_frames directory before) (fun _ _ => True.intro))
  intro before earlier
  exact earlier.trans (frame_extension_weaken
    (probe_read_only_appends_noncreation_frames file before) (fun _ _ => True.intro))

end CWE.TemporaryFileExecution
