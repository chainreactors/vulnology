import VulnologyExamples.BrowserStorageExamples
import Vulnology.CWE.ControlSphereModel

namespace VulnologyTests.Proofs.BrowserStorageExamples__ControlSphereModel

theorem case_524_cache_read_permitted_by_sphere_policy : (
open CWE CWE.BrowserStorageRuntime CWE.BrowserStorageExamples in
  let cache := cacheModel cacheRun
  let access : ControlSphereExposure Unit Nat Reader Cache Unit :=
    ⟨fun o s a c _ => cache.actorSphere c a = some s ∧ cache.readable o c a, fun _ _ _ _ _ => some true⟩
  SensitiveInformationInReadableCache cache () ∧ ¬ ExposureOfResourceToWrongSphere access ()
) :=
open CWE CWE.BrowserStorageExamples in
  ⟨actual_sensitive_cache_is_524_without_completed_read, no_unintended_provision_excludes_668
    (fun _ _ _ _ _ denied => Bool.noConfusion (Option.some.inj denied))⟩

end VulnologyTests.Proofs.BrowserStorageExamples__ControlSphereModel
