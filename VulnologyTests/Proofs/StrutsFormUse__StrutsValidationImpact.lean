import Vulnology.CWE.StrutsFormUse
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsFormUse__StrutsValidationImpact

theorem case_107_to_20 : (
open CWE CWE.Struts in ∀ {S K F : Type} {v : Form S K F} {uses : S → Prop} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsUnusedValidationForm v uses) (required : vld.Applies i) (omitted : StrutsUnusedValidationForm v uses → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsFormUse__StrutsValidationImpact
