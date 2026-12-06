import Vulnology.CWE.ProtectionAcceptability
import Vulnology.CWE.PrivacyPreviewReceipt

namespace CWE.SecurityUsability.Preview

open UI.Preview (Receipt)
abbrev Site := UI.Preview.Occurrence

/-- Browser observations establish the feature and occurrence. They leave the
user population and the causal response to independent use-context evidence. -/
def Conditional (e : UI.Preview.Evidence) :=
  e.security = true ∧ ∀ (h : HumanFactors Site String) (user : String),
    InsufficientPsychologicalAcceptability (fun s => s = e.occurrence ∧ e.security = true) h e.occurrence user ↔
      h.response e.occurrence user

theorem conditional_iff (e : UI.Preview.Evidence) : e.security = true ↔ Conditional e :=
  ⟨fun active => ⟨active, fun h u => causal_condition ⟨rfl, active⟩ h u⟩, And.left⟩

def inspect (receipt : Receipt) (reportRevision control : String) := receipt.interaction reportRevision control
def assess (receipt reportRevision control) := (inspect receipt reportRevision control).map (·.security)

theorem positive_iff (r rr c) : assess r rr c = .ok true ↔
    ∃ e, inspect r rr c = .ok e ∧ Conditional e := CheckedAssessment.positive_iff _ _ _ conditional_iff
theorem negative_iff (r rr c) : assess r rr c = .ok false ↔
    ∃ e, inspect r rr c = .ok e ∧ ¬ Conditional e := CheckedAssessment.negative_iff _ _ _ conditional_iff
theorem error_iff (r rr c err) : assess r rr c = .error err ↔
    inspect r rr c = .error err := CheckedAssessment.error_iff _ _ _

/-- Even if a benign user experiences excessive inconvenience, establishing
that the inconvenience encourages avoidance is an independent premise. -/
def noEncouragement : HumanFactors Site String :=
  ⟨fun _ _ => True, fun _ _ b => b = .inconvenience, fun _ _ _ _ _ => False⟩

theorem burden_alone (e : UI.Preview.Evidence) (u : String) :
    ¬ InsufficientPsychologicalAcceptability (fun s => s = e.occurrence ∧ e.security = true)
      noEncouragement e.occurrence u := no_encouragement fun _ _ _ _ => id

end CWE.SecurityUsability.Preview
