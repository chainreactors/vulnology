import Vulnology.CWE.StrutsActionForm
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsActionForm__StrutsValidationImpact

theorem case_108_to_20 : (
open CWE CWE.Struts in ∀ {S K F : Type} {b : Binding S K F} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsUnvalidatedActionForm b) (required : vld.Applies i) (omitted : StrutsUnvalidatedActionForm b → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsActionForm__StrutsValidationImpact
