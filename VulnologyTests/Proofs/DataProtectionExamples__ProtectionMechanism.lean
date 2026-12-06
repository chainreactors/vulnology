import VulnologyExamples.DataProtectionExamples
import Vulnology.CWE.ProtectionMechanism

namespace VulnologyTests.Proofs.DataProtectionExamples__ProtectionMechanism

theorem case_311_isolated_storage_can_enforce_sphere_containment : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in
  let req := { stored with sphereAccess := [] }
  let m := storage raw req
  let isolation := Protection.single (fun _ : Unit => True) (fun _ => req.sphereAccess = [])
    (fun o => ∀ r, ¬ m.accessibleOutside o r)
  MissingEncryptionOfSensitiveData m.handling () ∧ ¬ ProtectionMechanismFailure isolation () ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by
  refine ⟨raw_missing _ (Or.inl rfl), Protection.effective (c := ()) trivial rfl ?_⟩
  rintro r ⟨s, _, impossible⟩
  exact List.not_mem_nil impossible

end VulnologyTests.Proofs.DataProtectionExamples__ProtectionMechanism
