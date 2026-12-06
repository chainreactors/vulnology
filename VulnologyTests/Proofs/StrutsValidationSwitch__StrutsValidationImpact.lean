import Vulnology.CWE.StrutsValidationSwitch
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsValidationSwitch__StrutsValidationImpact

theorem case_109_to_20 : (
open CWE CWE.Struts in ∀ {d : Dispatch} {I : Type} {vld : InputValidation I} {i : I} (bad : StrutsValidatorTurnedOff d) (required : vld.Applies i) (omitted : StrutsValidatorTurnedOff d → vld.site.check i = none), ImproperInputValidation vld i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsValidationSwitch__StrutsValidationImpact
