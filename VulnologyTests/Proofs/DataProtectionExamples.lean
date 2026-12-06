import VulnologyExamples.DataProtectionExamples

namespace VulnologyTests.Proofs.DataProtectionExamples

theorem data_protection_repaired_311 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request, ¬ MissingEncryptionOfSensitiveData (handling repaired request) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.repaired_excludes_311

theorem data_protection_repaired_312 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request, ¬ CleartextStorageInAnotherControlSphere (storage repaired request) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.repaired_excludes_312

theorem data_protection_repaired_319 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request, ¬ CleartextTransmissionOfSensitiveData (disclosure repaired request) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.repaired_excludes_319

theorem data_protection_repaired_522 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request, ¬ InsufficientlyProtectedCredentials (credentials repaired request) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.repaired_excludes_522

theorem data_protection_repaired_523 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request login, ¬ UnprotectedLoginCredentials (loginModel repaired request login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.repaired_excludes_523

theorem data_protection_raw_sensitive : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in MissingEncryptionOfSensitiveData (handling raw transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact raw_missing transmitted (Or.inl rfl)

theorem data_protection_raw_critical : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in MissingEncryptionOfSensitiveData (handling raw { transmitted with sensitive := false, critical := true }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact raw_missing _ (Or.inr rfl)

theorem data_protection_raw_storage : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextStorageInAnotherControlSphere (storage raw stored) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.raw_storage

theorem data_protection_raw_transmission : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextTransmissionOfSensitiveData (disclosure raw transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.raw_transmission

theorem data_protection_encoded_cleartext : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextTransmissionOfSensitiveData (disclosure encoded transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.encoded_transmission

theorem data_protection_weak_encrypted : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ request, ¬ MissingEncryptionOfSensitiveData (handling weak request) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.weak_not_missing

theorem data_protection_weak_credentials_transmitted : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in InsufficientlyProtectedCredentials (credentials weak transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.weak_credentials

theorem data_protection_weak_credentials_stored : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in InsufficientlyProtectedCredentials (credentials weak stored) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.weak_storage_credentials

theorem data_protection_raw_login : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in UnprotectedLoginCredentials (loginModel raw transmitted login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.raw_login

theorem data_protection_weak_login : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in UnprotectedLoginCredentials (loginModel weak transmitted login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.weak_login

theorem data_protection_username_login : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in UnprotectedLoginCredentials (loginModel raw { transmitted with information := 1 } login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.username_login

theorem data_protection_exposed_key_credentials : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in InsufficientlyProtectedCredentials (credentials ignoreKeyExposure exposed) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.exposed_key_credentials

theorem data_protection_exposed_key_still_encrypted : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData (handling ignoreKeyExposure exposed) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.exposed_key_is_encrypted

theorem data_protection_exposed_key_refused : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired exposed = .error .exposedKey
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.exposed_key_refused

theorem data_protection_tls_label_no_protection : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextTransmissionOfSensitiveData (disclosure trustTLSLabel transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.tls_label_is_cleartext

theorem data_protection_missing_key_refused : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired { transmitted with key := none } = .error .missingKey
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.missing_key_refused

theorem data_protection_protection_failure_refused : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired { transmitted with sealAvailable := false } = .error .protectionFailed
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.protection_failure_refused

theorem data_protection_failure_fallback_leaks : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextTransmissionOfSensitiveData (disclosure fallbackOnFailure { transmitted with sealAvailable := false }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.failure_fallback_leaks

theorem data_protection_unknown_representation_refused : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in interpretObserved transmitted none = .error .unknownRepresentation
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unknown_representation_refused

theorem data_protection_peer_label_insufficient : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired { transmitted with authenticatedPeer := false } = .error .unauthenticatedPeer
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.peer_label_insufficient

theorem data_protection_storage_no_peer_required : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired { stored with authenticatedPeer := false } = emit stored (.idealSealed 50 2)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.storage_does_not_require_peer

theorem data_protection_valid_transfer_emits : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired transmitted = emit transmitted (.idealSealed 50 2)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.valid_transfer_not_vacuous

theorem data_protection_valid_storage_emits : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in repaired stored = emit stored (.idealSealed 50 2)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.safe_storage_not_vacuous

theorem data_protection_error_retained : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ history, (execute repaired { transmitted with key := none } history).2 = history ++ [⟨40, .error .missingKey⟩]
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.error_retained

theorem data_protection_unknown_error_retained : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ history, (observe transmitted none history).2 = history ++ [⟨40, .observationError .unknownRepresentation⟩]
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unknown_error_retained

theorem data_protection_no_artifact_no_finding : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData (handling (fun _ => .error .protectionFailed) transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.no_artifact_no_finding

theorem data_protection_critical_not_sensitive_storage : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextStorageInAnotherControlSphere (storage raw { stored with sensitive := false, critical := true }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_sensitive_excludes_storage _ _ rfl

theorem data_protection_no_relevant_data : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData (handling raw { transmitted with sensitive := false, critical := false }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_relevant_excludes_311 _ _ rfl rfl

theorem data_protection_non_credential : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ InsufficientlyProtectedCredentials (credentials raw { transmitted with credential := false }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_credential_excludes_522 _ _ rfl

theorem data_protection_no_sniffer : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextTransmissionOfSensitiveData (disclosure raw { transmitted with observable := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_observer_excludes_319 _ _ rfl

theorem data_protection_no_retrieval : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ InsufficientlyProtectedCredentials (credentials raw { transmitted with observable := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_observer_excludes_522 _ _ rfl

theorem data_protection_no_other_sphere : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextStorageInAnotherControlSphere (storage raw { stored with sphereAccess := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_other_sphere_excludes_312 _ _ rfl

theorem data_protection_wrong_info : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ (handling wrongInformation transmitted).Present () (.idealSealed 99 3) (.transmitted 7)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_info_not_same_information

theorem data_protection_unprotected_login_not_implies_retrieval : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in UnprotectedLoginCredentials (loginModel raw { transmitted with observable := [] } login) () ∧ ¬ InsufficientlyProtectedCredentials (credentials raw { transmitted with observable := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unprotected_login_without_retrieval

theorem data_protection_other_sphere_can_be_authorized : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextStorageInAnotherControlSphere (storage raw { stored with authorized := [(9, 2)] }) () ∧ ¬ InsufficientlyProtectedCredentials (credentials raw { stored with authorized := [(9, 2)] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.other_sphere_not_necessarily_unauthorized

theorem data_protection_authorized_sniffer : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextTransmissionOfSensitiveData (disclosure raw { transmitted with authorized := [(9, 2)] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.authorized_sniffer_not_319

theorem data_protection_same_sphere : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextStorageInAnotherControlSphere (storage raw { stored with productSphere := 2 }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.same_sphere_not_312

theorem data_protection_stored_not_transmitted : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextTransmissionOfSensitiveData (disclosure raw stored) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.stored_not_transmitted

theorem data_protection_transmitted_not_stored : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextStorageInAnotherControlSphere (storage raw transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.transmitted_not_stored

theorem data_protection_wrong_channel : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextTransmissionOfSensitiveData (disclosure raw { transmitted with observable := [(9, .transmitted 8)] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_channel_cannot_supply_observation

theorem data_protection_wrong_direction : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ UnprotectedLoginCredentials (loginModel raw { transmitted with sourceEndpoint := 11, targetEndpoint := 10 } login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact wrong_direction_excludes_523 _ _ _ (Or.inl (by decide))

theorem data_protection_no_login : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ UnprotectedLoginCredentials (loginModel raw { transmitted with login := none } login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact no_login_excludes_523 _ _ _ rfl

theorem data_protection_unrelated_login_information : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ UnprotectedLoginCredentials (loginModel raw { transmitted with information := 3 } login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unrelated_information_not_login

theorem data_protection_outside_scope : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData { handling raw transmitted with inScope := fun _ => False } ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.absent_scope_not_311

theorem data_protection_unreached : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData { handling raw transmitted with reached := fun _ => False } ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unreached_not_311

theorem data_protection_wrong_carrier : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ (handling raw transmitted).Present () (.idealSealed 50 2) (.transmitted 7)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_carrier_not_present

theorem data_protection_history_preserved : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ operation request history, List.IsPrefix history (execute operation request history).2
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact CWE.DataProtectionProtocol.execute_preserves_history

theorem data_protection_312_implies_311 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in MissingEncryptionOfSensitiveData (handling raw stored) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact cleartextStorage_implies_missingEncryption raw_storage

theorem data_protection_319_implies_311 : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in MissingEncryptionOfSensitiveData (handling encoded transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact cleartextTransmission_implies_missingEncryption encoded_transmission

theorem data_protection_critical_transmission : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CleartextTransmissionOfSensitiveData (disclosure raw { transmitted with sensitive := false, critical := true }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact ⟨.clear 2, 7, 9, ⟨trivial, trivial, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ⟨rfl, trivial⟩, ⟨by decide, rfl⟩, (by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide)⟩

theorem data_protection_missing_encryption_without_access : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in MissingEncryptionOfSensitiveData (handling raw { stored with sphereAccess := [], observable := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact raw_missing _ (Or.inl rfl)

theorem data_protection_known_observation_artifact : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in interpretObserved transmitted (some ⟨40, .transmitted 7, .clear 2⟩) = .ok ⟨.clear 2⟩
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.known_observation_has_artifact

theorem data_protection_wrong_occurrence_rejected : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in wrongOccurrence transmitted = .error .occurrenceMismatch
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_occurrence_rejected

theorem data_protection_wrong_channel_rejected : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in wrongLocation transmitted = .error .locationMismatch
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_channel_rejected

theorem data_protection_wrong_occurrence_audited : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ history, (observe transmitted (some ⟨41, .transmitted 7, .clear 2⟩) history).2 = history ++ [⟨40, .observationError .occurrenceMismatch⟩]
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_occurrence_audited

theorem data_protection_wrong_channel_audited : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ∀ history, (observe transmitted (some ⟨40, .transmitted 8, .idealSealed 50 2⟩) history).2 = history ++ [⟨40, .observationError .locationMismatch⟩]
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.wrong_channel_audited

theorem data_protection_unknown_channel_no_endpoints : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in channelEndpoints transmitted 8 = none
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unknown_channel_has_no_endpoints

theorem data_protection_unknown_channel_no_peer : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ Adequate transmitted (.idealSealed 50 2) 8
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in CWE.DataProtectionExamples.unknown_channel_has_no_peer_protection

end VulnologyTests.Proofs.DataProtectionExamples
