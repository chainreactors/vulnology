import Vulnology.CWE.SearchOrderExposure

namespace VulnologyTests.Proofs.SearchOrderExposure

theorem case_426_to_668 : (
open CWE SearchOrder in ∀ {O C L A R G B : Type} {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R} {p : ControlSphereExposure O G A R B} {o : O}, UntrustedSearchPath m a t o → (∀ actor x y l r, a.external o actor → m.changed a o actor x y → t.canSelect o y l r → t.outsideProduct o l r → ∃ g b, p.ExposedAt o g actor r b) → ExposureOfResourceToWrongSphere p o
) :=
fun bad aligned => CWE.SearchOrder.path_to_exposure bad aligned

theorem case_427_to_668 : (
open CWE SearchOrder in ∀ {O C L A G B : Type} {m : SearchOrder O C L} {a : SearchElementAuthority O A L} {p : ControlSphereExposure O G A L B} {o : O}, UncontrolledSearchPathElement m a o → (∀ c path loc actor, m.path o c = some path → a.governed o path → loc ∈ path → a.controls o actor loc → a.intended o actor loc = some false → ∃ g b, p.ExposedAt o g actor loc b) → ExposureOfResourceToWrongSphere p o
) :=
fun bad aligned => CWE.SearchOrder.element_to_exposure bad aligned

end VulnologyTests.Proofs.SearchOrderExposure
