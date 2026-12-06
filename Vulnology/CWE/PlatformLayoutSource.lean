import Vulnology.Theories.Material
import Vulnology.CWE.PlatformLayoutReplay
import Vulnology.CWE.PlatformLayout
import Vulnology.Theories.CheckedAssessment

namespace CWE.PlatformLayout.Source

structure Approval extends Receipt where
  component : Option Contract
  deriving Lean.FromJson

private def policy : (q : Rule) → Option Contract → Except Error q.Policy
  | .representation, _ => pure ()
  | .component, contract => CheckedInput.require .missingContract contract

def inspect (q : Rule) (r : Report) (provider client pr cr rr : String) (approval : Option Approval) :
    Except Error (Evidence q) := do
  let sizes ← read r provider client pr cr rr (approval.map (·.toReceipt))
  return ⟨sizes, ← policy q (approval.bind (·.component))⟩

def assess (q r provider client pr cr rr a) :=
  (inspect q r provider client pr cr rr a).map q.test

theorem positive_iff (q r provider client pr cr rr a) :
    assess q r provider client pr cr rr a = .ok true ↔
    ∃ e, inspect q r provider client pr cr rr a = .ok e ∧ q.meaning e :=
  CheckedAssessment.positive_iff _ _ _ q.correct

theorem negative_iff (q r provider client pr cr rr a) :
    assess q r provider client pr cr rr a = .ok false ↔
    ∃ e, inspect q r provider client pr cr rr a = .ok e ∧ ¬ q.meaning e :=
  CheckedAssessment.negative_iff _ _ _ q.correct

theorem error_iff (q r provider client pr cr rr a reason) :
    assess q r provider client pr cr rr a = .error reason ↔
    inspect q r provider client pr cr rr a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.PlatformLayout.Source
