import Vulnology.CWE.StrutsFrameworkUse
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsFrameworkUse__StrutsValidationImpact

theorem case_106_to_20 : (
open CWE CWE.Struts in ∀ {S F I : Type} {app : FrameworkUse S F} {v : InputValidation I} {i : I}, StrutsValidationFrameworkNotUsed app → v.Applies i → (StrutsValidationFrameworkNotUsed app → v.site.check i = none) → ImproperInputValidation v i
) :=
fun bad required skipped => CWE.Struts.unchecked_input bad required skipped

end VulnologyTests.Proofs.StrutsFrameworkUse__StrutsValidationImpact
