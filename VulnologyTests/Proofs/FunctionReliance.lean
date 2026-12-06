import Vulnology.CWE.FunctionReliance

namespace VulnologyTests.Proofs.FunctionReliance

theorem case_474_to_758_actual_consumer_distinguishes_deployed_implementations : (
open CWE in ∀ {R F U Env O Platform I Entity P V : Type}
    {m : FunctionEvolution R F U Env O Platform I} {use : EntityReliance R Entity U Env O P} {request}
    (entity : F → Entity) (property : U → P) (value : I → U → V),
  (m.use.inScope request → use.inScope request) →
  (∀ f u env out, m.Invoked request f u env out → use.uses request (entity f) u env out ∧ use.relies request (entity f) u env out (property u)) →
  (∀ f u env out a b, m.Invoked request f u env out → m.deployment f a → m.deployment f b → m.implementation f a ≠ m.implementation f b →
    value (m.implementation f a) u ≠ value (m.implementation f b) u) →
  (∀ f u env a b, m.deployment f a → m.deployment f b → use.guaranteed (entity f) u env (property u) →
    value (m.implementation f a) u = value (m.implementation f b) u) →
  UseOfFunctionWithInconsistentImplementations m request → RelianceOnUnguaranteedBehavior use request
) :=
@CWE.FunctionEvolution.deployment_difference_affects_relied_value

end VulnologyTests.Proofs.FunctionReliance
