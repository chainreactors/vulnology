import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsFieldValidation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.FieldCheck
open Source

abbrev Evidence := Link × String

def meaning (e : Evidence) := StrutsFormFieldWithoutValidator e.1 e.2

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    let (_,b) ← t.route a
    return (b,← property a b.properties)
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsFormFieldWithoutValidator
    infer_instance

end CWE.Struts.FieldCheck
