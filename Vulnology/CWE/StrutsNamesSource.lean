import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsFormNames
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.Names
open Source

abbrev Evidence := List Schema × String

def meaning (e : Evidence) := StrutsDuplicateValidationForms e.1 e.2

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    let form ← t.form a
    return (t.declarations,form.name)
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsDuplicateValidationForms
    infer_instance

end CWE.Struts.Names
