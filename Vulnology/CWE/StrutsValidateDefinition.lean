import Vulnology.CWE.StrutsBeanInheritance

namespace CWE.Struts

/-- One registered class, the framework validation signature, and the direct
superclass invocations owned by the class's local override of that signature. -/
structure ValidateDefinition (C M : Type) where
  bean : BeanInheritance C
  parentMethod : M
  superCalls : Option (List M)

def ValidateDefinition.inScope {C M : Type} (m : ValidateDefinition C M) :=
  m.bean.registered = some m.bean.selected ∧ m.bean.validBase

def ValidateDefinition.incomplete {C M : Type} (m : ValidateDefinition C M) : Prop :=
  match m.superCalls with
  | none => True
  | some calls => m.parentMethod ∉ calls

end CWE.Struts

namespace CWE

def StrutsIncompleteValidateMethod {C M : Type} (m : Struts.ValidateDefinition C M) : Prop :=
  m.inScope ∧ m.incomplete

theorem Struts.delegating_validate {C M : Type} {m : ValidateDefinition C M} {calls}
    (declared : m.superCalls = some calls) (direct : m.parentMethod ∈ calls) :
    ¬ StrutsIncompleteValidateMethod m := by
  rintro ⟨_, h⟩
  exact (by simpa [ValidateDefinition.incomplete,declared] using h : m.parentMethod ∉ calls) direct

end CWE
