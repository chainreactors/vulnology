import Vulnology.CWE.AuthorizationRules

namespace CWE.Authorization

structure Policy (Context : Type u) where
  required : Context → Prop
  entitled : Context → Prop

/-- A complete authorization observation at a specific request. The check
decision, configured grant and final delivery are independently observable. -/
structure Observation {Context : Type u} (context : Context) where
  configured : Bool
  check : Option Bool
  delivered : Bool
  deriving DecidableEq

variable {Context : Type u}

def Observation.model {context : Context} (o : Observation context) (p : Policy Context) : Authorization Unit where
  access := {
    inScope _ := True
    intended _ := p.entitled context
    specified _ := o.configured = true
    effective _ := o.delivered = true }
  required _ := p.required context
  check _ := o.check

theorem Observation.absent_iff {context : Context} (o : Observation context) (p : Policy Context)
    (absent : o.check = none) :
    (MissingAuthorization (o.model p) () ↔ p.required context) ∧
      ¬ IncorrectAuthorization (o.model p) () ∧
      (ImproperAuthorization (o.model p) () ↔ MissingAuthorization (o.model p) ()) := by
  have noWrong : ¬ IncorrectAuthorization (o.model p) () := by simp [IncorrectAuthorization, model, absent]
  refine ⟨?_, noWrong, improperAuthorization_iff_missing_or_incorrect.trans (or_iff_left noWrong)⟩
  simp [MissingAuthorization, Applies, model, absent]

theorem Observation.performed_iff {context : Context} (o : Observation context) (p : Policy Context)
    {decision : Bool} (performed : o.check = some decision) :
    ¬ MissingAuthorization (o.model p) () ∧
      (IncorrectAuthorization (o.model p) () ↔ p.required context ∧ ¬ (decision = true ↔ p.entitled context)) ∧
      (ImproperAuthorization (o.model p) () ↔ IncorrectAuthorization (o.model p) ()) := by
  have present : ¬ MissingAuthorization (o.model p) () := by simp [MissingAuthorization, model, performed]
  refine ⟨present, ?_, improperAuthorization_iff_missing_or_incorrect.trans (or_iff_right present)⟩
  simp [IncorrectAuthorization, Applies, model, DecisionCorrect, Decision.Agrees, performed]

end CWE.Authorization
