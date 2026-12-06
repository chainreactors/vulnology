import Vulnology.CWE.ComponentInclusion

namespace CWE

structure FunctionalityPolicy (Supplier Component : Type) where
  executable : Component → Prop
  intendedSource : Supplier → Component → Option Bool

def InclusionOfFunctionalityFromUntrustedControlSphere (i : ComponentInclusion S C)
    (p : FunctionalityPolicy S C) : Prop :=
  i.included ∧ p.executable i.component ∧ p.intendedSource i.supplier i.component = some false

theorem FunctionalityPolicy.approved {i : ComponentInclusion S C} {p : FunctionalityPolicy S C}
    (approved : p.intendedSource i.supplier i.component = some true) :
    ¬ InclusionOfFunctionalityFromUntrustedControlSphere i p := by
  rintro ⟨_,_,denied⟩
  rw [approved] at denied
  cases denied

end CWE
