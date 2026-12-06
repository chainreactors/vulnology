import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsValidationSwitch
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.Switch
open Source

abbrev Evidence := Route

def meaning (e : Evidence) := StrutsValidatorTurnedOff ⟨True,some e.enabled⟩

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    return (← t.route a).1
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsValidatorTurnedOff
    infer_instance

end CWE.Struts.Switch
