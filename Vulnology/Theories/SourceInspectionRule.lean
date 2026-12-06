import Vulnology.Theories.CheckedAssessment

namespace SourceInspection

/-- A source inspection and its decidable interpretation, with the exact source
and report revisions and an independently supplied policy. -/
structure Rule (Report Policy Error Evidence : Type) where
  inspect : Report → String → String → String → Policy → Except Error Evidence
  meaning : Evidence → Prop
  decideMeaning : DecidablePred meaning

variable {R P E A : Type}

def Rule.assess (rule : Rule R P E A) (r : R) (source sr rr : String) (p : P) :=
  (rule.inspect r source sr rr p).map fun e => @decide _ (rule.decideMeaning e)

theorem Rule.positive_iff (rule : Rule R P E A) (r source sr rr p) :
    rule.assess r source sr rr p = .ok true ↔ ∃ e, rule.inspect r source sr rr p = .ok e ∧ rule.meaning e := by
  letI := rule.decideMeaning
  exact CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.negative_iff (rule : Rule R P E A) (r source sr rr p) :
    rule.assess r source sr rr p = .ok false ↔ ∃ e, rule.inspect r source sr rr p = .ok e ∧ ¬ rule.meaning e := by
  letI := rule.decideMeaning
  exact CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem Rule.error_iff (rule : Rule R P E A) (r source sr rr p reason) :
    rule.assess r source sr rr p = .error reason ↔ rule.inspect r source sr rr p = .error reason :=
  CheckedAssessment.error_iff _ _ _

end SourceInspection
