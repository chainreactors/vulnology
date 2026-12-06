import Vulnology.CWE.StrutsFormNames
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsFormNames__StrutsValidationImpact

theorem case_102_to_20 : (
open CWE CWE.Struts in ∀ {S K F : Type} {forms : List (Form S K F)} {key : K} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsDuplicateValidationForms forms key) (required : vld.Applies i) (omitted : StrutsDuplicateValidationForms forms key → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsFormNames__StrutsValidationImpact
