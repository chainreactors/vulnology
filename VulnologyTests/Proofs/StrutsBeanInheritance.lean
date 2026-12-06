import Vulnology.CWE.StrutsBeanInheritance

namespace VulnologyTests.Proofs.StrutsBeanInheritance

theorem case_104_unregistered : (
open CWE CWE.Struts in ∀ {C : Type} {m : BeanInheritance C}, m.registered ≠ some m.selected → ¬ StrutsFormBeanWithoutValidationClass m
) :=
CWE.Struts.unregistered_class

end VulnologyTests.Proofs.StrutsBeanInheritance
