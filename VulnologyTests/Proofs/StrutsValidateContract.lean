import Vulnology.CWE.StrutsValidateContract

namespace VulnologyTests.Proofs.StrutsValidateContract

theorem case_103_to_573 : (
open CWE CWE.Struts in ∀ (m : ValidateDefinition String String) (required : CallerSpecification.Origin → Prop), StrutsIncompleteValidateMethod m → (∃ origin, required origin) → ImproperFollowingOfSpecificationByCaller (m.contract required) ()
) :=
fun m r h bound => (CWE.Struts.ValidateDefinition.required_iff m r).mpr ⟨h,bound⟩

end VulnologyTests.Proofs.StrutsValidateContract
