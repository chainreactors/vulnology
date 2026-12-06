import Vulnology.CWE.OptimizationReliance

namespace VulnologyTests.Proofs.OptimizationReliance

theorem case_1038_to_758_possible_effect_permitted_by_consumer_contract : (
open CWE in ∀ {Context Mechanism Effect Assumption Usage Environment Outcome : Type}
      {optimization : AutomatedOptimization Context Mechanism Effect Assumption}
      {consumer : EntityReliance Context Mechanism Usage Environment Outcome Assumption}
      {context : Context}
      (permitted : Mechanism → Usage → Environment → Effect → Prop),
    InsecureAutomatedOptimization optimization context →
    consumer.inScope context →
    (∀ mechanism effect assumption,
      optimization.uses context mechanism → optimization.canProduce context mechanism effect →
      optimization.unintended context mechanism effect →
      optimization.intendedSecurityAssumption context assumption →
      optimization.mayViolate context effect assumption →
      ∃ usage environment outcome, consumer.uses context mechanism usage environment outcome ∧
        consumer.relies context mechanism usage environment outcome assumption ∧
        permitted mechanism usage environment effect) →
    (∀ mechanism usage environment effect assumption,
      permitted mechanism usage environment effect →
      consumer.guaranteed mechanism usage environment assumption →
      ¬ optimization.mayViolate context effect assumption) →
    RelianceOnUnguaranteedBehavior consumer context
) :=
@CWE.insecureOptimization_with_contract_permitted_effect

end VulnologyTests.Proofs.OptimizationReliance
