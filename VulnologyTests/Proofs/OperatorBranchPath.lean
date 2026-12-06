import Vulnology.CWE.OperatorBranchPath

namespace VulnologyTests.Proofs.OperatorBranchPath

theorem case_480_to_670_every_admitted_traversal_of_the_substituted_operation_disagrees : (
open CWE CWE.OperatorApplicationProtocol in ∀ primitive env state req (domain : Int × Int → Prop),
  IncorrectOperator (model (.perform primitive) env state req) () →
  (∀ right, req.right = some right → domain (state.cell, right)) →
  (ChangesLogic primitive env.intended → ∀ operands, domain operands →
    truth (evaluate primitive operands.1 operands.2).2 ≠ truth (evaluate env.intended operands.1 operands.2).2) →
  AlwaysIncorrectControlFlowImplementation (branchPath primitive env.intended domain)
) :=
open CWE CWE.OperatorApplicationProtocol in fun _ _ _ _ _ => uniformSubstitution_implies_incorrectPath

end VulnologyTests.Proofs.OperatorBranchPath
