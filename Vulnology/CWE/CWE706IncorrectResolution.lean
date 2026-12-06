import Vulnology.CWE.ReferenceResolution

/-! CWE-706, Class. The same supplied reference is resolved and used to access
a resource outside the intended control sphere. Resolving alone is insufficient. -/
namespace CWE

universe u v w
variable {Request : Type u} {Name : Type v} {Resource : Type w}

abbrev IncorrectlyResolvedReference (m : ReferenceResolution Request Name Resource)
    (request : Request) : Prop :=
  m.inScope request ∧ ∃ name resource,
    m.supplied request name ∧ m.resolves request name resource ∧
      m.uses request name resource ∧ ¬ m.intended request resource

theorem intendedReferenceUses_exclude_incorrectResolution
    {m : ReferenceResolution Request Name Resource}
    (intended : ∀ request name resource, m.inScope request → m.supplied request name →
      m.resolves request name resource → m.uses request name resource → m.intended request resource)
    (request : Request) : ¬ IncorrectlyResolvedReference m request := by
  rintro ⟨scope, name, resource, supplied, resolves, used, outside⟩
  exact outside (intended request name resource scope supplied resolves used)

end CWE
