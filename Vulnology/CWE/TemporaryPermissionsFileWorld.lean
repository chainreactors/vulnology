import Vulnology.CWE.TemporaryPermissionsExecutionCore

/-! File-world identity is a pure execution-state contract. Concrete operation
preservation and observation transport depend on this contract independently. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Resource identity is relative to these three original fields. -/
abbrev FileWorld := Environment × FileInformationRuntime.Store × Nat

def Snapshot.fileWorld (snapshot : Snapshot) : FileWorld :=
  (snapshot.environment, snapshot.files.store, snapshot.version)

def State.fileWorld (state : State) : FileWorld :=
  state.snapshot.fileWorld

def SameFileWorld (before after : State) : Prop :=
  after.fileWorld = before.fileWorld

theorem SameFileWorld.refl (state : State) : SameFileWorld state state := by
  rfl

theorem SameFileWorld.trans {before middle after : State}
    (first : SameFileWorld before middle) (second : SameFileWorld middle after) :
    SameFileWorld before after := by
  exact Eq.trans second first

theorem same_snapshot_retains_original_file_world (before after : State)
    (same : after.snapshot = before.snapshot) : SameFileWorld before after := by
  exact congrArg Snapshot.fileWorld same

end CWE.TemporaryFileExecution
