import Vulnology.CWE.PrivateVariableAccess
import Vulnology.CWE.ControlSphereModel

namespace CWE.Encapsulation

/-- Runtime observations identify the invoked method and the particular value
or modification actually provided at a site. A method can use a private
field internally without providing that field to its caller. -/
structure MethodProvision (Observation Method Sphere Actor Variable Site : Type) where
  invoked : Observation → Method
  provided : Observation → Sphere → Actor → Variable → Site → Prop
  intended : Observation → Sphere → Actor → Variable → Site → Option Bool

def MethodAccess.exposure (methods : MethodAccess Method Variable Site)
    (use : MethodProvision Observation Method Sphere Actor Variable Site) :
    ControlSphereExposure Observation Sphere Actor Variable Site where
  provided := fun o sphere actor v site =>
    methods.publicMethod (use.invoked o) ∧ methods.privateVariable v ∧
      methods.readsOrModifies (use.invoked o) v site ∧ use.provided o sphere actor v site
  intended := use.intended

/-- The access site witnessed by the child must also be the site of the
observed provision to the same actor in the denied sphere. -/
theorem MethodAccess.critical_exposure_iff (m : MethodAccess Method Variable Site)
    (use : MethodProvision Observation Method Sphere Actor Variable Site) (critical : Variable → Prop)
    (o sphere actor v site) (important : critical v) :
    (m.exposure use).ExposedAt o sphere actor v site ↔
      AccessToCriticalPrivateVariableViaPublicMethod m critical (use.invoked o) v ∧
        m.readsOrModifies (use.invoked o) v site ∧ use.provided o sphere actor v site ∧
        use.intended o sphere actor v site = some false := by
  constructor
  · rintro ⟨⟨pub, priv, access, observed⟩, denied⟩
    exact ⟨⟨important, pub, priv, site, access⟩, access, observed, denied⟩
  · rintro ⟨⟨_, pub, priv, _⟩, access, observed, denied⟩
    exact ⟨⟨pub, priv, access, observed⟩, denied⟩

theorem MethodAccess.no_provision_excludes_exposure (m : MethodAccess Method Variable Site)
    (use : MethodProvision Observation Method Sphere Actor Variable Site) (o)
    (absent : ∀ s a v site, ¬ use.provided o s a v site) :
    ¬ ExposureOfResourceToWrongSphere (m.exposure use) o := by
  rintro ⟨s, a, v, site, ⟨_, _, _, actual⟩, _⟩
  exact absent s a v site actual

end CWE.Encapsulation
