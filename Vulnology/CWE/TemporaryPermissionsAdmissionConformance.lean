import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.Theories.ExceptStateProperties

/-! A successful prospective admission approves every positive authority it
adds. Failed plans remain evidence, including their explicit false decision;
the original state/first-error laws continue to cover every failed outcome. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions ExceptState

def ApprovedProspective : ProspectiveObservation → Prop
  | .fileGrant _ _ _ _ _ intended => intended = true
  | .exposure _ _ _ _ intended => intended = true
  | .parentBlocked _ _ _ => True

/-- The history is arbitrary and retained byte-for-byte. Only the newly added
prospective suffix is required to be approved. No earlier frame is relabeled. -/
def ApprovedPlanSuffix (history : List Frame) (state : State) : Prop :=
  ∃ suffix, state.frames = history ++ suffix ∧
    ∀ frame ∈ suffix, ∃ observation,
      frame.effect = .planned observation ∧ ApprovedProspective observation

private theorem approved_suffix_initial (state : State) : ApprovedPlanSuffix state.frames state := by
  exact ⟨[], by simp, by simp⟩

private theorem approved_emit (history : List Frame) (observation : ProspectiveObservation)
    (approved : ApprovedProspective observation) :
    SuccessPreserves (ApprovedPlanSuffix history) (emit (.planned observation)) := by
  intro before valid value after actual
  rw [recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot] at actual
  cases actual
  rcases valid with ⟨suffix, frames, all⟩
  refine ⟨suffix ++ [⟨before.frames.length, before.commandIndex, before.snapshot,
    .planned observation⟩], ?_, ?_⟩
  · simp only [frames, List.append_assoc]
  · intro frame present
    rcases List.mem_append.mp present with present | present
    · exact all frame present
    · have same := List.mem_singleton.mp present
      subst frame
      exact ⟨observation, rfl, approved⟩

/-- Rejection may occur after recording an unapproved plan. Since the following
guard has no success, it imposes no successful-history premise on that record. -/
private theorem emitted_plan_before_failure (history : List Frame)
    (observation : ProspectiveObservation) (reason : Failure) :
    SuccessPreserves (ApprovedPlanSuffix history)
      (emit (.planned observation) >>= fun _ => (throw reason : Action Unit)) := by
  intro before valid value after actual
  rw [ExceptState.run_bind,
    recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot] at actual
  cases actual

private theorem approved_file_grant (history : List Frame) (input : Creation)
    (prepared : CreationContext) (observer : Nat) (principalClass : PrincipalClass)
    (action : ModeAction) :
    SuccessPreserves (ApprovedPlanSuffix history)
      (plannedFileGrant input prepared observer principalClass action) := by
  unfold plannedFileGrant
  split
  · refine success_bind _ _ _ (success_get _) (fun state => ?_)
    refine success_bind _ _ _ (success_lift _ _) (fun intended => ?_)
    cases intended with
    | false => exact emitted_plan_before_failure _ _ _
    | true =>
        exact success_bind _ _ _ (approved_emit _ _ rfl) (fun _ => success_pure _ _)
  · exact success_pure _ _

private theorem approved_exposure (history : List Frame) (input : Creation)
    (prepared : CreationContext) (actor : Nat)
    (exposure : TemporaryFileExposure ModeAction) :
    SuccessPreserves (ApprovedPlanSuffix history) (plannedExposure input prepared actor exposure) := by
  unfold plannedExposure
  refine success_bind _ _ _ (success_get _) (fun state => ?_)
  refine success_bind _ _ _ (success_lift _ _) (fun intended => ?_)
  cases intended with
  | false => exact emitted_plan_before_failure _ _ _
  | true =>
      exact success_bind _ _ _ (approved_emit _ _ rfl) (fun _ => success_pure _ _)

private theorem approved_block (history : List Frame) (actor : Nat) (probe : Probe)
    (reason : TemporaryPermissionsRuntime.Failure) :
    SuccessPreserves (ApprovedPlanSuffix history) (retainPlannedBlock actor probe reason) := by
  unfold retainPlannedBlock
  exact success_bind _ _ _ (approved_emit _ _ True.intro) (fun _ => success_pure _ _)

private theorem approved_parent_bit (history : List Frame) (actor : Nat)
    (directory : Resource) (probe : Probe) (action : ModeAction) :
    SuccessPreserves (ApprovedPlanSuffix history) (parentBit actor directory probe action) := by
  unfold parentBit
  refine success_bind _ _ _ (success_get _) (fun state => ?_)
  refine success_bind _ _ _ (success_lift _ _) (fun permission => ?_)
  split
  · exact success_bind _ _ _ (approved_block _ _ _ _) (fun _ => success_pure _ _)
  · exact success_throw _ _
  · exact success_pure _ _

private theorem approved_subject (history : List Frame) (input : Creation)
    (prepared : CreationContext) (actor : Nat) :
    SuccessPreserves (ApprovedPlanSuffix history) (planSubject input prepared actor) := by
  unfold planSubject
  refine success_bind _ _ _ (success_get _) (fun state => ?_)
  split
  · exact success_bind _ _ _ (approved_block _ _ _ _) (fun _ => approved_block _ _ _ _)
  · exact success_throw _ _
  · refine success_bind _ _ _ (approved_parent_bit _ _ _ _ _) (fun names => ?_)
    refine success_bind _ _ _ (success_if _ _ _ (approved_exposure _ _ _ _ _)) (fun _ => ?_)
    refine success_bind _ _ _ (approved_parent_bit _ _ _ _ _) (fun search => ?_)
    split
    · refine success_bind _ _ _ (success_lift _ _) (fun principalClass => ?_)
      split
      · exact approved_exposure _ _ _ _ _
      · exact success_pure _ _
    · exact success_pure _ _

private theorem successful_admission_preserves_approved_suffix (history : List Frame)
    (input : Creation) (prepared : CreationContext) :
    SuccessPreserves (ApprovedPlanSuffix history) (admitCreation input prepared) := by
  unfold admitCreation
  refine success_bind _ _ _ (success_get _) (fun state => ?_)
  refine success_bind _ _ _ (success_lift _ _) (fun observer => ?_)
  refine success_bind _ _ _ (success_lift _ _) (fun principalClass => ?_)
  refine success_bind _ _ _
    (success_forM _ _ _ (fun action => approved_file_grant _ _ _ _ _ action)) (fun _ => ?_)
  exact success_forM _ _ _ (fun actor => approved_subject _ _ _ actor)

theorem successful_admission_adds_only_explicitly_approved_prospective_authority
    (input : Creation) (prepared : CreationContext) (before after : State)
    (success : StateT.run (ExceptT.run (admitCreation input prepared)) before = (.ok (), after)) :
    ProspectiveExtension before after ∧ ApprovedPlanSuffix before.frames after := by
  constructor
  · have extension :=
      admission_preserves_all_original_execution_data_and_appends_only_prospective_records
        input prepared before
    rw [success] at extension
    exact extension
  · exact successful_admission_preserves_approved_suffix before.frames input prepared before
      (approved_suffix_initial before) () after success

end CWE.TemporaryFileExecution
