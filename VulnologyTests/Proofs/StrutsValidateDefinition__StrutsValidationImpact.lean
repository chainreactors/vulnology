import Vulnology.CWE.StrutsValidateDefinition
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsValidateDefinition__StrutsValidationImpact

theorem case_103_to_20 : (
open CWE CWE.Struts in ∀ {C M I : Type} {m : ValidateDefinition C M} {v : InputValidation I} {i : I}, StrutsIncompleteValidateMethod m → v.Applies i → (StrutsIncompleteValidateMethod m → v.site.check i = none) → ImproperInputValidation v i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsValidateDefinition__StrutsValidationImpact
