import Vulnology.CWE.StrutsBeanContract

namespace VulnologyTests.Proofs.StrutsBeanContract

theorem case_104_to_573 : (
open CWE CWE.Struts in ∀ (m : BeanInheritance String) (required : CallerSpecification.Origin → Prop), StrutsFormBeanWithoutValidationClass m → (∃ origin, required origin) → ImproperFollowingOfSpecificationByCaller (m.contract required) ()
) :=
fun m r h bound => (CWE.Struts.BeanInheritance.required_iff m r).mpr ⟨h,bound⟩

end VulnologyTests.Proofs.StrutsBeanContract
