import Vulnology.CWE.OptimizationComponentInteraction

namespace VulnologyTests.Proofs.OptimizationComponentInteraction

theorem case_1038_to_435_observed_optimization_effect_in_component_composition : (
open CWE CWE.OptimizationInteraction in ∀ {Context Mechanism Consumer Effect Assumption : Type}
      {opt : AutomatedOptimization Context Mechanism Effect Assumption}
      {c : Composition Context Mechanism Consumer Effect Assumption} {context : Context},
    InsecureAutomatedOptimization opt context →
    c.inScope context →
    (∀ mechanism effect assumption, opt.uses context mechanism → opt.optimizesCodeAutomatically mechanism →
      opt.canProduce context mechanism effect → opt.unintended context mechanism effect →
      opt.intendedSecurityAssumption context assumption → opt.mayViolate context effect assumption →
      ∃ consumer, c.connected context mechanism consumer ∧ c.optimizerConforms context mechanism ∧
        c.consumerConforms context consumer ∧ c.observed context mechanism consumer effect ∧
        c.required context consumer assumption) →
    (∀ mechanism consumer effect assumption, c.observed context mechanism consumer effect →
      opt.mayViolate context effect assumption →
      c.preserves context effect assumption → False) →
    ImproperInteraction c.interaction context
) :=
@CWE.OptimizationInteraction.optimizationBreaksIntegratedContract

end VulnologyTests.Proofs.OptimizationComponentInteraction
