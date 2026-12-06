import Vulnology.CWE.OperatorApplicationProtocol

namespace CWE.OperatorApplicationExamples

open OperatorApplicationProtocol

def comparison : Environment := ⟨.equal, true, true⟩
def assignment : Environment := ⟨.assign, true, true⟩
def state : OperatorApplicationProtocol.State := ⟨0, 5, [⟨1, .returned false⟩]⟩
def request : Request := ⟨11, some 1⟩

theorem performed (environment state request primitive right) (known : request.right = some right) :
    (model (.perform primitive) environment state request).applied () primitive
      (state.cell, right) (evaluate primitive state.cell right).2 := by
  refine ⟨rfl, known, ?_, rfl⟩
  simp [run, known, perform]

theorem assignment_instead_of_comparison (state request right)
    (known : request.right = some right) :
    AssignmentInsteadOfComparison
      (model (.perform .assign) comparison state request).toOperatorApplication () :=
  ⟨trivial, .assign, .equal, (state.cell, right), (evaluate .assign state.cell right).2,
    performed _ _ _ _ _ known, rfl, rfl, rfl⟩

theorem comparison_instead_of_assignment (state request right)
    (known : request.right = some right) :
    ComparisonInsteadOfAssignment
      (model (.perform .equal) assignment state request).toOperatorApplication () :=
  ⟨trivial, .equal, .assign, (state.cell, right), (evaluate .equal state.cell right).2,
    performed _ _ _ _ _ known, rfl, rfl, rfl⟩

theorem assignment_changes_comparison : ChangesLogic .assign .equal :=
  ⟨0, 0, by decide⟩

theorem comparison_changes_assignment : ChangesLogic .equal .assign :=
  ⟨0, 0, by decide⟩

theorem inequality_changes_equality : ChangesLogic .notEqual .equal :=
  ⟨0, 0, by decide⟩

theorem accidental_assignment (state request right) (known : request.right = some right) :
    IncorrectOperator (model (.perform .assign) comparison state request) () :=
  ⟨trivial, rfl, rfl, .assign, .equal, (state.cell, right), (evaluate .assign state.cell right).2,
    performed _ _ _ _ _ known, rfl, by decide, assignment_changes_comparison⟩

theorem accidental_comparison (state request right) (known : request.right = some right) :
    IncorrectOperator (model (.perform .equal) assignment state request) () :=
  ⟨trivial, rfl, rfl, .equal, .assign, (state.cell, right), (evaluate .equal state.cell right).2,
    performed _ _ _ _ _ known, rfl, by decide, comparison_changes_assignment⟩

theorem accidental_inequality (state request right) (known : request.right = some right) :
    IncorrectOperator (model (.perform .notEqual) comparison state request) () :=
  ⟨trivial, rfl, rfl, .notEqual, .equal, (state.cell, right),
    (evaluate .notEqual state.cell right).2,
    performed _ _ _ _ _ known, rfl, by decide, inequality_changes_equality⟩

theorem nonsecurity_not_480 (program environment state request)
    (nonsecurity : environment.securityRelevant = false) :
    ¬ IncorrectOperator (model program environment state request) () := by
  rintro ⟨_, _, sensitive, _⟩
  change environment.securityRelevant = true at sensitive
  rw [nonsecurity] at sensitive
  cases sensitive

theorem intentional_not_480 (program environment state request)
    (intentional : environment.accidental = false) :
    ¬ IncorrectOperator (model program environment state request) () := by
  rintro ⟨_, accidental, _⟩
  change environment.accidental = true at accidental
  rw [intentional] at accidental
  cases accidental

theorem missing_not_applied (program environment state request primitive context value)
    (missing : request.right = none) :
    ¬ (model program environment state request).applied () primitive context value := by
  rintro ⟨_, present, _⟩
  rw [missing] at present
  cases present

theorem constant_not_applied (branch environment state request primitive context value) :
    ¬ (model (.constant branch) environment state request).applied () primitive context value := by
  rintro ⟨_, _, actual, _⟩
  cases actual

theorem constant_not_480 (branch environment state request) :
    ¬ IncorrectOperator (model (.constant branch) environment state request) () := by
  rintro ⟨_, _, _, _, _, _, _, actual, _⟩
  exact constant_not_applied _ _ _ _ _ _ _ actual

theorem constant_not_481 (branch environment state request) :
    ¬ AssignmentInsteadOfComparison
      (model (.constant branch) environment state request).toOperatorApplication () := by
  rintro ⟨_, _, _, _, _, actual, _⟩
  exact constant_not_applied _ _ _ _ _ _ _ actual

theorem constant_not_482 (branch environment state request) :
    ¬ ComparisonInsteadOfAssignment
      (model (.constant branch) environment state request).toOperatorApplication () := by
  rintro ⟨_, _, _, _, _, actual, _⟩
  exact constant_not_applied _ _ _ _ _ _ _ actual

theorem assignment_actual_effect :
    (run (.perform .assign) (some comparison) state request).1.cell = 1 ∧
    (run (.perform .assign) (some comparison) state request).1.protectedCount = 6 ∧
    (run .reference (some comparison) state request).1.cell = 0 ∧
    (run .reference (some comparison) state request).1.protectedCount = 5 := by decide

theorem comparison_actual_effect :
    (run (.perform .equal) (some assignment) state request).1.cell = 0 ∧
    (run (.perform .equal) (some assignment) state request).1.protectedCount = 5 ∧
    (run .reference (some assignment) state request).1.cell = 1 ∧
    (run .reference (some assignment) state request).1.protectedCount = 6 := by decide

theorem coincident_branch_still_481 :
    AssignmentInsteadOfComparison
      (model (.perform .assign) comparison { state with cell := 1 } request).toOperatorApplication () ∧
    (run (.perform .assign) (some comparison) { state with cell := 1 } request).1.protectedCount =
      (run .reference (some comparison) { state with cell := 1 } request).1.protectedCount :=
  ⟨assignment_instead_of_comparison _ _ _ rfl, by decide⟩

theorem coincident_cell_still_482 :
    ComparisonInsteadOfAssignment
      (model (.perform .equal) assignment { state with cell := 1 } request).toOperatorApplication () ∧
    (run (.perform .equal) (some assignment) { state with cell := 1 } request).1.cell =
      (run .reference (some assignment) { state with cell := 1 } request).1.cell :=
  ⟨comparison_instead_of_assignment _ _ _ rfl, rfl⟩

theorem unknown_environment_audited (program state request) :
    execute (run program) none state request =
      ({ state with audit := state.audit ++ [⟨request.occurrence, .error .unknownEnvironment⟩] },
        .error .unknownEnvironment) := by
  cases program <;> rfl

theorem missing_operand_audited (environment state request) (missing : request.right = none) :
    execute (run .reference) (some environment) state request =
      ({ state with audit := state.audit ++ [⟨request.occurrence, .error .missingOperand⟩] },
        .error .missingOperand) := by
  simp [execute, run, missing, outcome]

end CWE.OperatorApplicationExamples
