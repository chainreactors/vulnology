import Vulnology.CWE.TemporaryPermissionsCreationCommitContract
import Vulnology.CWE.TemporaryPermissionsHistoryStability

/-! Bridge an original admitted creation receipt to one real fresh-append
step for an old resource. All state projections come from the original
created frame. No commit tail, preparation or evaluator is reconstructed. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

variable {input : Creation} {before after : State} {outcome : Except Failure Unit}
    {frame : Frame} {creator group : Nat} {file directory : Resource} {mode : CreationMode}

/-- The original receipt supplies a fresh store append and the matching
control append at its actual created-frame snapshot. Later probe state is
not substituted for that historical commit. -/
theorem AdmittedCreationCommit.original_append
    (commit : AdmittedCreationCommit input before after outcome frame creator group file directory mode) :
    ∃ extension : FileInformationRuntime.FreshNodeAppend before.files.store frame.snapshot.files.store,
      extension.node.id = input.id ∧
        ∃ control : TemporaryPermissionsRuntime.NodeControl,
          TemporaryPermissionsRuntime.ControlAppend before.environment frame.snapshot.environment
            extension.node.id control := by
  rcases commit with ⟨prepared, guardAfter, _, _, _, _, _, plans,
    next, _, extension, exactNode, payload⟩
  dsimp only at payload
  rcases payload with ⟨_, _, _, _, _, exactFrame, _⟩
  have sameEnvironment : guardAfter.environment = before.environment :=
    congrArg Snapshot.environment plans.1
  have exactId : extension.node.id = input.id := by
    rw [exactNode]
  let actualExtension : FileInformationRuntime.FreshNodeAppend
      before.files.store frame.snapshot.files.store := {
    node := extension.node
    appended := by
      simpa only [exactFrame, State.snapshot] using extension.appended
    freshId := extension.freshId
    freshName := extension.freshName }
  refine ⟨actualExtension, exactId,
    ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩, ?_⟩
  constructor <;>
    simp only [actualExtension, exactFrame, State.snapshot, sameEnvironment, exactNode]

/-- Transport the same old path/node into the receipt's actual committed
store/version. Each witness is the original single append, independently
of whether the later creation probes succeeded or failed. -/
theorem AdmittedCreationCommit.old_resource_step
    (commit : AdmittedCreationCommit input before after outcome frame creator group file directory mode)
    (old : Resource) (aligned : old.snapshot = before.files.store) :
    TemporaryPermissionsRuntime.FreshResourceStep (before.environment, old)
      (frame.snapshot.environment,
        {old with version := frame.snapshot.version, snapshot := frame.snapshot.files.store}) := by
  obtain ⟨extension, _, control, environmentExtension⟩ := commit.original_append
  cases old with
  | mk oldVersion oldStore oldPath oldNode =>
      dsimp only at aligned
      subst oldStore
      exact ⟨{store := extension, path := rfl, node := rfl}, control, environmentExtension⟩

/-- Instantiate the existing complete observation law for this actual commit.
The old validation is explicit; all permission/required/intent errors and
ordered ancestor content remain those of the old resource's own state. -/
theorem AdmittedCreationCommit.preserves_old_resource_observations
    (commit : AdmittedCreationCommit input before after outcome frame creator group file directory mode)
    (old : Resource) (aligned : old.snapshot = before.files.store)
    (resolved : FileInformationRuntime.Resolved)
    (validated : TemporaryPermissionsRuntime.validateResource before.environment old = .ok resolved) :
    TemporaryPermissionsRuntime.ResourceObservationStability (before.environment, old)
      (frame.snapshot.environment,
        {old with version := frame.snapshot.version, snapshot := frame.snapshot.files.store}) resolved := by
  exact TemporaryPermissionsRuntime.fresh_resource_step_preserves_complete_observations _ _
    (commit.old_resource_step old aligned) resolved validated

end CWE.TemporaryFileExecution
