namespace CWE.Struts

/-- The registered implementation belongs to one bean in one deployed module.
The lineage is the selected class and its complete transitive superclass chain.
Validator roots come from the framework version used by that module. -/
structure BeanInheritance (Class : Type) where
  selected : Class
  registered : Option Class
  lineage : List Class
  validatorRoots : List Class

def BeanInheritance.validBase {C : Type} (m : BeanInheritance C) : Prop :=
  ∃ parent ∈ m.lineage, parent ∈ m.validatorRoots

end CWE.Struts

namespace CWE

def StrutsFormBeanWithoutValidationClass {C : Type} (m : Struts.BeanInheritance C) : Prop :=
  m.registered = some m.selected ∧ ¬ m.validBase

theorem Struts.unregistered_class {C : Type} {m : BeanInheritance C}
    (absent : m.registered ≠ some m.selected) : ¬ StrutsFormBeanWithoutValidationClass m :=
  fun bad => absent bad.1

end CWE
