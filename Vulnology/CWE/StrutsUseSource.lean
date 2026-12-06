import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsFormUse
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.Use
open Source

abbrev Evidence := Schema × List Nat

def meaning (e : Evidence) := StrutsUnusedValidationForm e.1 (· ∈ e.2)

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    return (← t.form a,← t.usedSites a)
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsUnusedValidationForm
    infer_instance

end CWE.Struts.Use
