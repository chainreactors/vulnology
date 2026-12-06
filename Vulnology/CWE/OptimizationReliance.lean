import Vulnology.CWE.CWE1038InsecureAutomatedOptimization
import Vulnology.CWE.EntityRelianceCore

namespace CWE

theorem insecureOptimization_with_contract_permitted_effect :
    ∀ {Context Mechanism Effect Assumption Usage Environment Outcome : Type}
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
    RelianceOnUnguaranteedBehavior consumer context := by
  intro Context Mechanism Effect Assumption Usage Environment Outcome optimization consumer context
    permitted child inScope bind respects
  obtain ⟨mechanism, effect, assumption, used, _, possible, unintended, intended, violates⟩ := child
  obtain ⟨usage, environment, outcome, actual, relied, allowed⟩ :=
    bind mechanism effect assumption used possible unintended intended violates
  exact ⟨inScope, mechanism, usage, environment, outcome, assumption, actual, relied,
    fun guaranteed => respects mechanism usage environment effect assumption allowed guaranteed violates⟩

namespace OptimizationReliance

def auditConsumer (required : Nat) (archived : Option (List Nat))
    (usesAudit : Bool) (allowed : List Nat → Prop) :
    EntityReliance Unit Unit Unit Unit (List Nat) Unit where
  inScope := fun _ => True
  uses := fun _ _ _ _ output => archived = some output
  relies := fun _ _ _ _ _ _ => usesAudit = true
  guaranteed := fun _ _ _ _ => ∀ output, allowed output →
    (output.filter (fun event => event == 7)).length = required

end OptimizationReliance
end CWE
