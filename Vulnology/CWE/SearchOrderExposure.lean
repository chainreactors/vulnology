import Vulnology.CWE.SearchOrder
import Vulnology.CWE.ControlSphereModel

namespace CWE.SearchOrder

/-- A location outside direct product control is a resource exposure only
when the product actually affords a denied capability at this observation. -/
theorem path_to_exposure {m : SearchOrder O C L} {a : SearchPathAuthority O A C}
    {t : SearchTarget O C L R} {p : ControlSphereExposure O G A R B} {o : O}
    (bad : UntrustedSearchPath m a t o)
    (aligned : ∀ actor x y l r, a.external o actor → m.changed a o actor x y →
      t.canSelect o y l r → t.outsideProduct o l r → ∃ g b, p.ExposedAt o g actor r b) :
    ExposureOfResourceToWrongSphere p o := by
  obtain ⟨_, actor, x, y, _, l, r, ext, changed, _, _, selected, outside⟩ := bad
  obtain ⟨g,b,exposed⟩ := aligned actor x y l r ext changed selected outside
  exact ⟨g,actor,r,b,exposed⟩

/-- Pre-existing write access to an element need not be a capability furnished
by the product. The bridge keeps the same location and actor. -/
theorem element_to_exposure {m : SearchOrder O C L} {a : SearchElementAuthority O A L}
    {p : ControlSphereExposure O G A L B} {o : O} (bad : UncontrolledSearchPathElement m a o)
    (aligned : ∀ c path loc actor, m.path o c = some path → a.governed o path → loc ∈ path →
      a.controls o actor loc → a.intended o actor loc = some false → ∃ g b, p.ExposedAt o g actor loc b) :
    ExposureOfResourceToWrongSphere p o := by
  obtain ⟨c,path,used,governed,loc,mem,actor,control,denied⟩ := bad
  obtain ⟨g,b,exposed⟩ := aligned c path loc actor used governed mem control denied
  exact ⟨g,actor,loc,b,exposed⟩

end CWE.SearchOrder
