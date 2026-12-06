import Vulnology.CWE.StrutsConfigSource
import Vulnology.CWE.StrutsActionForm
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.ActionForm
open Source

abbrev Evidence := Link

def meaning (e : Evidence) := StrutsUnvalidatedActionForm e

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let t ← observe p source sr rr a
    return (← t.route a).2
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsUnvalidatedActionForm
    infer_instance

end CWE.Struts.ActionForm
