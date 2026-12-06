import Vulnology.CWE.StrutsBeanInheritance
import Vulnology.CWE.StrutsValidationImpact

namespace VulnologyTests.Proofs.StrutsBeanInheritance__StrutsValidationImpact

theorem case_104_to_20 : (
open CWE CWE.Struts in ∀ {C I : Type} {m : BeanInheritance C} {v : InputValidation I} {i : I}, StrutsFormBeanWithoutValidationClass m → v.Applies i → (StrutsFormBeanWithoutValidationClass m → v.site.check i = none) → ImproperInputValidation v i
) :=
fun bad required omitted => CWE.Struts.unchecked_input bad required omitted

end VulnologyTests.Proofs.StrutsBeanInheritance__StrutsValidationImpact
