import Vulnology.CWE.ControlSphereModel

namespace CWE

/-- One product-mediated transfer. In the two observations the recipient
has, or has not, received the transferred object. Control refers to a
capability over the same resource and behavior in the same affected sphere. -/
structure SphereTransfer (Sphere Actor Resource Behavior : Type) where
  product : Sphere
  origin : Sphere
  destination : Sphere
  crossed : Resource → Prop
  control : ControlSphereExposure Bool Sphere Actor Resource Behavior

def SphereTransfer.across (m : SphereTransfer G A R B) : Prop :=
  m.origin ≠ m.destination ∧ (m.product = m.origin ∨ m.product = m.destination)

def SphereTransfer.granted (m : SphereTransfer G A R B) (g : G) (a : A) (r : R) (b : B) : Prop :=
  m.crossed r ∧ ¬ m.control.provided false g a r b ∧ m.control.ExposedAt true g a r b

def IncorrectResourceTransferBetweenSpheres (m : SphereTransfer G A R B) : Prop :=
  m.across ∧ ∃ g a r b, m.granted g a r b

theorem SphereTransfer.no_new_control {m : SphereTransfer G A R B}
    (already : ∀ g a r b, m.crossed r → m.control.provided true g a r b → m.control.provided false g a r b) :
    ¬ IncorrectResourceTransferBetweenSpheres m := by
  rintro ⟨_,g,a,r,b,moved,absent,actual,_⟩
  exact absent (already g a r b moved actual)

end CWE
