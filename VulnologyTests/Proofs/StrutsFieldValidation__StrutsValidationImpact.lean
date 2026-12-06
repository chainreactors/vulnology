import Vulnology.CWE.StrutsFieldValidation
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsFieldValidation__StrutsValidationImpact

theorem case_105_to_20 : (
open CWE CWE.Struts in ∀ {S K F : Type} {b : Binding S K F} {field : F} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsFormFieldWithoutValidator b field) (required : vld.Applies i) (omitted : StrutsFormFieldWithoutValidator b field → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsFieldValidation__StrutsValidationImpact
