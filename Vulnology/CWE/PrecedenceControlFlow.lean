import Vulnology.CWE.ExpressionPrecedenceProtocol
import Vulnology.CWE.ControlFlowImplementation

namespace CWE.ExpressionPrecedenceProtocol

def expressionPath (parser : Parser) (environment : Environment) (program : Program) :
    ControlFlowImplementation Request Event Unit where
  calculation := {
    inScope := fun _ => True
    produced := fun request event => evaluate parser environment program request = .computed event
    correct := fun _ event => event.value = denote environment.intended event.context
    consumed := fun _ _ _ => False }
  follows := fun _ _ _ => True

theorem uniform_regrouping_changes_the_path {parser environment tokens parsed request event}
    (known : parser tokens = .ok parsed)
    (reached : evaluate parser environment (.expression (some tokens)) request = .computed event)
    (uniform : ChangesLogic environment parsed.tree environment.intended → ∀ context,
      environment.admissible context = true → denote parsed.tree context ≠ denote environment.intended context)
    (wrong : OperatorPrecedenceLogicError (model parser environment (.expression (some tokens)) request event reached) ()) :
    AlwaysIncorrectControlFlowImplementation (expressionPath parser environment (.expression (some tokens))) := by
  obtain ⟨_, _, _, rfl⟩ := expression_event known reached
  obtain ⟨_, _, _, _, _, ⟨rfl, _, _⟩, rfl, _, _, _, changed⟩ := wrong
  refine ⟨(), ⟨request, _, trivial, reached, trivial⟩, ?_⟩
  intro other result _ actual _
  obtain ⟨context, _, admissible, rfl⟩ := expression_event known actual
  exact uniform changed context admissible

end CWE.ExpressionPrecedenceProtocol
