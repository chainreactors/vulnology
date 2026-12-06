import Vulnology.CWE.DataProtectionModel

namespace VulnologyTests.Proofs.DataProtectionModel

theorem case_523_to_522_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Endpoint Actor : Type} {m : LoginProtection Occurrence Information Carrier Resource Channel Endpoint}
    {credentials : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (same : credentials.disclosure.handling = m.handling)
    (credential : credentials.authenticationCredential (m.handling.information occurrence))
    (susceptible : ∀ carrier channel, m.handling.Present occurrence carrier (.transmitted channel) →
      ¬ m.adequate occurrence carrier channel (m.handling.information occurrence) →
      ∃ actor, ¬ credentials.disclosure.authorized actor (m.handling.information occurrence) ∧
        credentials.disclosure.canObserve actor (.transmitted channel) carrier ∧
        credentials.disclosure.canRecover actor carrier (m.handling.information occurrence))
    (bad : UnprotectedLoginCredentials m occurrence),
  InsufficientlyProtectedCredentials credentials occurrence
) :=
@CWE.unprotectedLogin_with_recovery_implies_insufficientCredentials

theorem case_312_to_311_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Sphere : Type}
  {m : StorageControlSpheres Occurrence Information Carrier Resource Channel Sphere} {occurrence : Occurrence},
  CleartextStorageInAnotherControlSphere m occurrence → MissingEncryptionOfSensitiveData m.handling occurrence
) :=
@CWE.cleartextStorage_implies_missingEncryption

theorem case_319_to_311_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Actor : Type}
  {m : DataDisclosure Occurrence Information Carrier Resource Channel Actor} {occurrence : Occurrence},
  CleartextTransmissionOfSensitiveData m occurrence → MissingEncryptionOfSensitiveData m.handling occurrence
) :=
@CWE.cleartextTransmission_implies_missingEncryption

end VulnologyTests.Proofs.DataProtectionModel
