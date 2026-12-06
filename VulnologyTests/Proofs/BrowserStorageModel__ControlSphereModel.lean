import Vulnology.CWE.BrowserStorageModel
import Vulnology.CWE.ControlSphereModel

namespace VulnologyTests.Proofs.BrowserStorageModel__ControlSphereModel

theorem case_524_to_668_provided_read_at_the_external_sphere : (
open CWE in ∀ {O C I A S B : Type} (cache : CachedInformation O C I A S)
    (access : ControlSphereExposure O S A C B) (read : B) o,
  (∀ c a s, cache.usedCache o c → cache.actorSphere c a = some s → cache.readable o c a →
    access.provided o s a c read) →
  (∀ c a s, cache.actorSphere c a = some s → s ≠ cache.intendedSphere c → access.intended o s a c read = some false) →
  SensitiveInformationInReadableCache cache o → ExposureOfResourceToWrongSphere access o
) :=
fun cache access read o provides denies ⟨entry, _, actor, sphere, _, used, membership, outside, readable⟩ =>
  ⟨sphere, actor, entry, read, provides entry actor sphere used membership readable, denies entry actor sphere membership outside⟩

end VulnologyTests.Proofs.BrowserStorageModel__ControlSphereModel
