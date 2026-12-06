import Vulnology.CWE.TemporaryPermissionsCreationCommitContract
import Vulnology.CWE.TemporaryPermissionsAdmissionCoverage

/-! Retain coverage from the same original successful guard carried by an
admitted creation commit. The original source and continuation equations tie
the witnesses to the same input, final outcome and retained state. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

variable {input : Creation} {before after : State} {outcome : Except Failure Unit}
    {frame : Frame} {creator group : Nat} {file directory : Resource} {mode : CreationMode}

/-- Overall creation need not finish successfully. Coverage comes from its
actual original admission, before the same original creation/probe continuation.
Unqueried or blocked intentions remain outside the existing coverage contract. -/
theorem AdmittedCreationCommit.original_admission_coverage
    (commit : AdmittedCreationCommit input before after outcome frame creator group file directory mode) :
    ∃ (prepared : CreationContext) (guardAfter : State) (continuation : Unit → Action Unit)
        (observer : Nat) (observerClass : PrincipalClass),
      CreationPreparation before input prepared ∧
      (∀ admission : Creation → CreationContext → Action Unit,
        StateT.run (ExceptT.run (createWithAdmission admission input)) before =
          StateT.run (ExceptT.run (admission input prepared >>= continuation)) before) ∧
      StateT.run (ExceptT.run (admitCreation input prepared)) before = (.ok (), guardAfter) ∧
      StateT.run (ExceptT.run (continuation ())) guardAfter = (outcome, after) ∧
      ProspectiveExtension before guardAfter ∧
      AdmissionCoverage input prepared before observer observerClass := by
  rcases commit with ⟨prepared, guardAfter, continuation, preparation, source,
    guard, continued, _, _⟩
  obtain ⟨extension, observer, observerClass, coverage⟩ :=
    successful_admission_covers_original_authority input prepared before guardAfter guard
  exact ⟨prepared, guardAfter, continuation, observer, observerClass,
    preparation, source, guard, continued, extension, coverage⟩

end CWE.TemporaryFileExecution
