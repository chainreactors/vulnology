import Vulnology.CWE.StrutsBeanInheritance
import Vulnology.Mod.CallerSpecification

namespace CWE.Struts.BeanInheritance

variable {C : Type}

/-- The host identifies the authority requiring this framework's base class
for this registration. The actual outcome is the selected class's lineage. -/
def contract (m : BeanInheritance C) (required : CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Unit Unit Unit (List C) Unit where
  behavior _ := {
    inScope _ := m.registered = some m.selected
    specified _ _ _ := True
    performs _ _ _ chain := chain = m.lineage
    conforms _ _ _ chain := ∃ parent ∈ chain, parent ∈ m.validatorRoots }
  required _ _ _ origin _ := required origin

theorem required_iff (m : BeanInheritance C) (required : CallerSpecification.Origin → Prop) :
    ImproperFollowingOfSpecificationByCaller (m.contract required) () ↔
      StrutsFormBeanWithoutValidationClass m ∧ ∃ origin, required origin := by
  constructor
  · rintro ⟨origin, _, scope, _, _, chain, ⟨_, req⟩, observed, wrong⟩
    change chain = m.lineage at observed
    subst chain
    exact ⟨⟨scope, wrong⟩, origin, req⟩
  · rintro ⟨⟨registered, missing⟩, origin, req⟩
    exact ⟨origin, (), registered, (), (), m.lineage, ⟨trivial, req⟩, rfl, missing⟩

end CWE.Struts.BeanInheritance
