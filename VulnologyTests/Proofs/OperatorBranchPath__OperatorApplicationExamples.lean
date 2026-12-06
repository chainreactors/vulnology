import Vulnology.CWE.OperatorBranchPath
import VulnologyExamples.OperatorApplicationExamples

namespace VulnologyTests.Proofs.OperatorBranchPath__OperatorApplicationExamples

theorem case_480_and_670_inverted_equality_changes_every_branch_result : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in IncorrectOperator (model (.perform .notEqual) comparison state request) () ∧
  AlwaysIncorrectControlFlowImplementation (branchPath .notEqual comparison.intended (fun _ => True))
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in by
  have defect := accidental_inequality state request 1 rfl
  refine ⟨defect, uniformSubstitution_implies_incorrectPath defect (fun _ _ => trivial) ?_⟩
  intro _ operands _
  rcases operands with ⟨left,right⟩
  by_cases equal : left = right <;> simp [evaluate, truth, comparison, bne, equal]

theorem case_480_assignment_can_agree_on_a_reachable_operand_pair : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in IncorrectOperator (model (.perform .assign) comparison state request) () ∧
  ¬ AlwaysIncorrectControlFlowImplementation (branchPath .assign comparison.intended (fun _ => True))
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ⟨accidental_assignment state request 1 rfl,
    coincidentBranch_excludes_incorrectPath (operands := (1,1)) trivial (by decide)⟩

end VulnologyTests.Proofs.OperatorBranchPath__OperatorApplicationExamples
