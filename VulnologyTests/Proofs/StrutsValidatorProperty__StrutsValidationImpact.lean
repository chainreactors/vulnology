import Vulnology.CWE.StrutsValidatorProperty
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsValidatorProperty__StrutsValidationImpact

theorem case_110_to_20 : (
open CWE CWE.Struts in ∀ {S K F : Type} {b : Binding S K F} {v : Form S K F} {field : F} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsValidatorWithoutFormField b v field) (required : vld.Applies i) (omitted : StrutsValidatorWithoutFormField b v field → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsValidatorProperty__StrutsValidationImpact
