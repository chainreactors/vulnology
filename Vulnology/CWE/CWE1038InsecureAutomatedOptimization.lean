import Vulnology.CWE.AutomatedOptimizationModel

namespace CWE

variable {Context : Type u} {Mechanism : Type v} {Effect : Type w} {Assumption : Type x}

/-- The same unintended optimization effect may violate the same independently
intended security assumption. Neither compiler provenance, a current wrong
result nor a missing specification guarantee is an extra requirement. -/
def InsecureAutomatedOptimization
    (m : AutomatedOptimization Context Mechanism Effect Assumption) (context : Context) : Prop :=
  ∃ mechanism effect assumption,
    m.uses context mechanism ∧ m.optimizesCodeAutomatically mechanism ∧
    m.canProduce context mechanism effect ∧ m.unintended context mechanism effect ∧
    m.intendedSecurityAssumption context assumption ∧ m.mayViolate context effect assumption

theorem no_unintended_optimization_effect_excludes_1038
    {m : AutomatedOptimization Context Mechanism Effect Assumption} {context}
    (controlled : ∀ mechanism effect, m.uses context mechanism →
      m.optimizesCodeAutomatically mechanism → m.canProduce context mechanism effect →
      ¬ m.unintended context mechanism effect) :
    ¬ InsecureAutomatedOptimization m context := by
  rintro ⟨mechanism, effect, _, used, automatic, produced, unintended, _⟩
  exact controlled mechanism effect used automatic produced unintended

theorem security_preserving_optimizations_exclude_1038
    {m : AutomatedOptimization Context Mechanism Effect Assumption} {context}
    (safe : ∀ mechanism effect assumption, m.uses context mechanism →
      m.optimizesCodeAutomatically mechanism → m.canProduce context mechanism effect →
      m.unintended context mechanism effect → m.intendedSecurityAssumption context assumption →
      ¬ m.mayViolate context effect assumption) :
    ¬ InsecureAutomatedOptimization m context := by
  rintro ⟨mechanism, effect, assumption, used, automatic, produced, unintended, intended, violates⟩
  exact safe mechanism effect assumption used automatic produced unintended intended violates

end CWE
