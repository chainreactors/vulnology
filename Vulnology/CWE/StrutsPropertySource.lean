import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsValidatorProperty
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.ValidatorProperty
open Source

abbrev Evidence := Link × Schema × String

def meaning (e : Evidence) := StrutsValidatorWithoutFormField e.1 e.2.1 e.2.2

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    let (_,b) ← t.route a
    let v ← t.form a
    if !b.candidates.contains v then throw .differentBinding
    return (b,v,← property a v.fields)
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsValidatorWithoutFormField Binding.matches
    infer_instance

end CWE.Struts.ValidatorProperty
