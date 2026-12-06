import Vulnology.CWE.CWE1038InsecureAutomatedOptimization
import Vulnology.CWE.InteractionWeaknesses

namespace CWE.OptimizationInteraction

structure Composition (Context Mechanism Consumer Effect Assumption : Type) where
  inScope : Context → Prop
  connected : Context → Mechanism → Consumer → Prop
  optimizerConforms : Context → Mechanism → Prop
  consumerConforms : Context → Consumer → Prop
  observed : Context → Mechanism → Consumer → Effect → Prop
  required : Context → Consumer → Assumption → Prop
  preserves : Context → Effect → Assumption → Prop

def Composition.interaction {Context Mechanism Consumer Effect Assumption : Type}
    (c : Composition Context Mechanism Consumer Effect Assumption) :
    ComponentInteraction Context (Sum Mechanism Consumer) Effect where
  inScope := c.inScope
  integrates context left right := match left, right with
    | .inl mechanism, .inr consumer => c.connected context mechanism consumer
    | _, _ => False
  independentlyCorrect context entity := match entity with
    | .inl mechanism => c.optimizerConforms context mechanism
    | .inr consumer => c.consumerConforms context consumer
  produces context left right effect := match left, right with
    | .inl mechanism, .inr consumer => c.observed context mechanism consumer effect
    | _, _ => False
  correct context _ right effect := match right with
    | .inr consumer => ∀ assumption, c.required context consumer assumption → c.preserves context effect assumption
    | .inl _ => True

theorem optimizationBreaksIntegratedContract :
    ∀ {Context Mechanism Consumer Effect Assumption : Type}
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
    ImproperInteraction c.interaction context := by
  intro Context Mechanism Consumer Effect Assumption opt c context defect scope bind fails
  obtain ⟨mechanism, effect, assumption, used, automatic, possible, unintended, intended, violation⟩ := defect
  obtain ⟨consumer, connected, optimizerOK, consumerOK, ran, required⟩ :=
    bind mechanism effect assumption used automatic possible unintended intended violation
  exact ⟨scope, .inl mechanism, .inr consumer, effect, (by intro same; cases same),
    connected, optimizerOK, consumerOK, ran, fun correct => fails mechanism consumer effect assumption ran violation (correct assumption required)⟩

end CWE.OptimizationInteraction
