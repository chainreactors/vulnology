import Vulnology.CWE.FunctionEvolutionCore
import Vulnology.CWE.EntityRelianceCore

namespace CWE.FunctionEvolution

theorem deployment_difference_affects_relied_value {R F U Env O Platform I Entity P V : Type}
    {m : FunctionEvolution R F U Env O Platform I} {use : EntityReliance R Entity U Env O P} {request}
    (entity : F → Entity) (property : U → P) (value : I → U → V)
    (scope : m.use.inScope request → use.inScope request)
    (consumes : ∀ f u env out, m.Invoked request f u env out →
      use.uses request (entity f) u env out ∧ use.relies request (entity f) u env out (property u))
    (distinguishes : ∀ f u env out a b, m.Invoked request f u env out → m.deployment f a → m.deployment f b →
      m.implementation f a ≠ m.implementation f b → value (m.implementation f a) u ≠ value (m.implementation f b) u)
    (stable : ∀ f u env a b, m.deployment f a → m.deployment f b → use.guaranteed (entity f) u env (property u) →
      value (m.implementation f a) u = value (m.implementation f b) u)
    (inconsistent : UseOfFunctionWithInconsistentImplementations m request) :
    RelianceOnUnguaranteedBehavior use request := by
  obtain ⟨inScope, f, u, env, out, actual, _, a, b, first, second, different⟩ := inconsistent
  obtain ⟨observed, relied⟩ := consumes f u env out actual
  exact ⟨scope inScope, entity f, u, env, out, property u, observed, relied, fun guarantee =>
    distinguishes f u env out a b actual first second different (stable f u env a b first second guarantee)⟩

end CWE.FunctionEvolution
