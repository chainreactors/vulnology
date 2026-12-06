import Vulnology.CWE.PrecedenceControlFlow

namespace VulnologyTests.Proofs.PrecedenceControlFlow

theorem case_783_to_670_admissible_operands_disagree_on_the_expression_path : (
open CWE CWE.ExpressionPrecedenceProtocol in ∀ {parser : Parser} {environment : Environment} {tokens parsed request event},
  parser tokens = .ok parsed →
  ∀ reached : evaluate parser environment (.expression (some tokens)) request = .computed event,
  (ChangesLogic environment parsed.tree environment.intended → ∀ context, environment.admissible context = true →
    denote parsed.tree context ≠ denote environment.intended context) →
  OperatorPrecedenceLogicError (model parser environment (.expression (some tokens)) request event reached) () →
  AlwaysIncorrectControlFlowImplementation (expressionPath parser environment (.expression (some tokens)))
) :=
@CWE.ExpressionPrecedenceProtocol.uniform_regrouping_changes_the_path

end VulnologyTests.Proofs.PrecedenceControlFlow
