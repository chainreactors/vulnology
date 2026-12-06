import Vulnology.Mod.ReferenceResolution

namespace CWE

/-- Who controls the supplied name is independent of how the product resolves it.
The context fixes the namespace and the approved resource sphere. -/
structure ControlledReference (Occurrence Name Resource : Type) where
  reference : ReferenceResolution Occurrence Name Resource
  externallyControlled : Occurrence → Name → Prop

def ControlledReference.crosses (m : ControlledReference O N R) (o : O) (n : N) (r : R) : Prop :=
  m.reference.inScope o ∧ m.reference.supplied o n ∧ m.externallyControlled o n ∧
    m.reference.resolves o n r ∧ m.reference.uses o n r ∧ ¬ m.reference.intended o r

def ExternallyControlledReferenceToAnotherSphere (m : ControlledReference O N R) (o : O) : Prop :=
  ∃ n r, m.crosses o n r

theorem ControlledReference.contained (m : ControlledReference O N R) (o : O)
    (within : ∀ n r, m.reference.uses o n r → m.reference.intended o r) :
    ¬ ExternallyControlledReferenceToAnotherSphere m o := by
  rintro ⟨n, r, _, _, _, _, used, outside⟩
  exact outside (within n r used)

end CWE
