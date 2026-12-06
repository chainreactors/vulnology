import VulnologyExamples.PasswordRepresentationExamples

namespace VulnologyTests.Proofs.PasswordRepresentationExamples

theorem password_representation_direct_available_recovery : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (choice : Representation) (request : Request) (isPassword : Bool)
    (keys : Option (List (Nat × Nat))) (budget actor resource : Nat)
    (_password : isPassword = true) (_location : request.location = .stored resource)
    (_observed : (actor, request.location) ∈ request.observable) (_feasible : 0 < budget)
    (_produced : recoverCarrier RecoveryFailure.unknownKeys keys actor
      (represent choice request.information) = .ok (some request.information)),
  (directModel choice request isPassword keys budget).RecoveryAt ()
      (represent choice request.information) resource actor ()
) :=
CWE.PasswordRepresentationExamples.direct_available_recovery

theorem password_representation_authorized_sealed_administrator_can_recover : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) ()
) :=
CWE.PasswordRepresentationExamples.authorized_sealed_administrator_can_recover

theorem password_representation_administrator_recovery_is_not_unauthorized_credential_exposure : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ InsufficientlyProtectedCredentials
      (DataProtectionProtocol.credentials (representedOutput (.idealSealed 50)) storedRequest) ()
) :=
CWE.PasswordRepresentationExamples.administrator_recovery_is_not_unauthorized_credential_exposure

theorem password_representation_plaintext_storage_can_be_recovered_without_a_key : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage (directModel .clear storedRequest true none 1) ()
) :=
CWE.PasswordRepresentationExamples.plaintext_storage_can_be_recovered_without_a_key

theorem password_representation_known_missing_key_retains_known_absence : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (directModel (.idealSealed 50) storedRequest true (some []) 1).produces () 9 () = .ok none
) :=
CWE.PasswordRepresentationExamples.known_missing_key_retains_known_absence

theorem password_representation_known_missing_key_excludes_this_direct_recovery_model : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some []) 1) ()
) :=
CWE.PasswordRepresentationExamples.known_missing_key_excludes_this_direct_recovery_model

theorem password_representation_unknown_keys_retains_error_distinct_from_known_absence : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (directModel (.idealSealed 50) storedRequest true none 1).produces () 9 () =
      .error .unknownKeys ∧
    (directModel (.idealSealed 50) storedRequest true none 1).produces () 9 () ≠ .ok none
) :=
CWE.PasswordRepresentationExamples.unknown_keys_retains_error_distinct_from_known_absence

theorem password_representation_recovery_record_retains_original_result_and_arbitrary_history : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (occurrence : Nat) (result : Except RecoveryFailure (Option Nat))
    (history : List RecoveryAudit),
  (recordRecovery occurrence result history).1 = result ∧
    (recordRecovery occurrence result history).2 =
      history ++ [⟨occurrence, summarizeRecovery result⟩]
) :=
CWE.PasswordRepresentationExamples.recovery_record_retains_original_result_and_arbitrary_history

theorem password_representation_unknown_key_error_is_retained_in_redacted_audit : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (history : List RecoveryAudit),
  (recordRecovery storedRequest.occurrence
      ((directModel (.idealSealed 50) storedRequest true none 1).produces () 9 ()) history).2 =
      history ++ [⟨31, .error .unknownKeys⟩]
) :=
CWE.PasswordRepresentationExamples.unknown_key_error_is_retained_in_redacted_audit

theorem password_representation_known_absent_recovery_has_a_distinct_redacted_audit : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (history : List RecoveryAudit),
  (recordRecovery storedRequest.occurrence
      ((directModel (.idealSealed 50) storedRequest true (some []) 1).produces () 9 ()) history).2 =
      history ++ [⟨31, .absent⟩]
) :=
CWE.PasswordRepresentationExamples.known_absent_recovery_has_a_distinct_redacted_audit

theorem password_representation_nonpassword_stored_output_is_not_recoverable_password_storage : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ RecoverablePasswordStorage (directModel .clear storedRequest false none 1) ()
) :=
CWE.PasswordRepresentationExamples.nonpassword_stored_output_is_not_recoverable_password_storage

theorem password_representation_transmitted_output_is_not_stored_password_recovery : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ RecoverablePasswordStorage (directModel .publicEncoding
      {storedRequest with location := .transmitted 8, observable := [(9, .transmitted 8)]}
      true none 1) ()
) :=
CWE.PasswordRepresentationExamples.transmitted_output_is_not_stored_password_recovery

theorem password_representation_another_resource_cannot_supply_the_stored_input : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1).RecoveryAt
      () (.idealSealed 50 42) 8 9 ()
) :=
CWE.PasswordRepresentationExamples.another_resource_cannot_supply_the_stored_input

theorem password_representation_original_bounded_dictionary_produces_the_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in CredentialAcquisitionProtocol.run dictionaryContext dictionaryPlan = .obtained 42
) :=
CWE.PasswordRepresentationExamples.original_bounded_dictionary_produces_the_password

theorem password_representation_feasible_dictionary_recovers_the_same_stored_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage
      (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext) ()
) :=
CWE.PasswordRepresentationExamples.feasible_dictionary_recovers_the_same_stored_password

theorem password_representation_insufficient_dictionary_budget_retains_original_error : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (dictionaryModel (.idealSealed 50) storedRequest true
      {dictionaryContext with budget := 1}).produces () 9 dictionaryPlan =
        .error (.acquisition .budgetExceeded)
) :=
CWE.PasswordRepresentationExamples.insufficient_dictionary_budget_retains_original_error

theorem password_representation_no_feasible_dictionary_plan_under_zero_budget : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ RecoverablePasswordStorage
      (dictionaryModel (.idealSealed 50) storedRequest true {dictionaryContext with budget := 0}) ()
) :=
CWE.PasswordRepresentationExamples.no_feasible_dictionary_plan_under_zero_budget

theorem password_representation_unavailable_dictionary_input_retains_original_error : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (dictionaryModel (.idealSealed 50) storedRequest true
      {dictionaryContext with dictionary := []}).produces () 9 dictionaryPlan =
        .error (.acquisition .unavailableInput)
) :=
CWE.PasswordRepresentationExamples.unavailable_dictionary_input_retains_original_error

theorem password_representation_wrong_dictionary_candidate_is_not_the_same_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext).produces
      () 9 ⟨.guess, 0⟩ = .ok (some 0) ∧
    ¬ (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext).RecoveryAt
      () (.idealSealed 50 42) 7 9 ⟨.guess, 0⟩
) :=
CWE.PasswordRepresentationExamples.wrong_dictionary_candidate_is_not_the_same_password

theorem password_representation_dictionary_failure_preserves_original_redacted_history : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (history : List CredentialAcquisitionProtocol.Audit),
  (CredentialAcquisitionProtocol.execute {dictionaryContext with budget := 1} dictionaryPlan history).2 =
      history ++ [⟨.guess, 1, 1, .error .budgetExceeded⟩]
) :=
CWE.PasswordRepresentationExamples.dictionary_failure_preserves_original_redacted_history

theorem password_representation_adapted_dictionary_error_retains_exact_reason_and_prior_audit : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ∀ (history : List RecoveryAudit),
  (recordRecovery storedRequest.occurrence
      ((dictionaryModel (.idealSealed 50) storedRequest true
        {dictionaryContext with budget := 1}).produces () 9 dictionaryPlan) history).2 =
      history ++ [⟨31, .error (.acquisition .budgetExceeded)⟩]
) :=
CWE.PasswordRepresentationExamples.adapted_dictionary_error_retains_exact_reason_and_prior_audit

theorem password_representation_actual_public_encoding_is_weak : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in WeakPasswordEncoding (encodingModel publicEncodingRequest) ()
) :=
CWE.PasswordRepresentationExamples.actual_public_encoding_is_weak

theorem password_representation_actual_weak_cipher_encoding_is_weak : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in WeakPasswordEncoding (encodingModel weakCipherRequest) ()
) :=
CWE.PasswordRepresentationExamples.actual_weak_cipher_encoding_is_weak

theorem password_representation_weak_cipher_stays_encrypted_and_not_cleartext : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in encrypted (encode 42 .weakCipher).1 ∧ ¬ cleartext (encode 42 .weakCipher).1
) :=
CWE.PasswordRepresentationExamples.weak_cipher_stays_encrypted_and_not_cleartext

theorem password_representation_reversible_strong_encoding_is_not_weak : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakPasswordEncoding (encodingModel strongEncodingRequest) ()
) :=
CWE.PasswordRepresentationExamples.reversible_strong_encoding_is_not_weak

theorem password_representation_plaintext_without_encoding_is_not_weak_encoding : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakPasswordEncoding (encodingModel plaintextWithoutEncoding) ()
) :=
CWE.PasswordRepresentationExamples.plaintext_without_encoding_is_not_weak_encoding

theorem password_representation_unperformed_weak_encoding_is_not_an_actual_weak_password_encoding : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakPasswordEncoding (encodingModel {publicEncodingRequest with performed := false}) ()
) :=
CWE.PasswordRepresentationExamples.unperformed_weak_encoding_is_not_an_actual_weak_password_encoding

theorem password_representation_a_decoder_is_not_an_actual_password_encoder : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakPasswordEncoding
      {encodingModel publicEncodingRequest with coding :=
        {(encodingModel publicEncodingRequest).coding with direction := .decode}} ()
) :=
CWE.PasswordRepresentationExamples.a_decoder_is_not_an_actual_password_encoder

theorem password_representation_an_unrelated_scheme_cannot_supply_actual_encoding_weakness : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakMechanism (.idealSealed 50) (.publicEncoding 42)
) :=
CWE.PasswordRepresentationExamples.an_unrelated_scheme_cannot_supply_actual_encoding_weakness

theorem password_representation_encoding_a_nonpassword_is_not_weak_password_encoding : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in ¬ WeakPasswordEncoding (encodingModel {publicEncodingRequest with information := 7}) ()
) :=
CWE.PasswordRepresentationExamples.encoding_a_nonpassword_is_not_weak_password_encoding

theorem password_representation_weak_actual_encoding_needs_no_storage : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in WeakPasswordEncoding (encodingModel publicEncodingRequest) () ∧
    ¬ RecoverablePasswordStorage (directModel .publicEncoding
      {storedRequest with location := .transmitted 8, observable := [(9, .transmitted 8)]}
      true none 1) ()
) :=
CWE.PasswordRepresentationExamples.weak_actual_encoding_needs_no_storage

theorem password_representation_stored_recoverability_does_not_imply_weak_encoding : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) () ∧
    ¬ WeakPasswordEncoding (encodingModel strongEncodingRequest) ()
) :=
CWE.PasswordRepresentationExamples.stored_recoverability_does_not_imply_weak_encoding

theorem password_representation_weak_encoding_with_the_same_stored_output_uses_the_conditional_bridge : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage (directModel .publicEncoding storedRequest true none 1) ()
) :=
CWE.PasswordRepresentationExamples.weak_encoding_with_the_same_stored_output_uses_the_conditional_bridge

theorem password_representation_recovered_password_with_explicit_unauthorized_observation_uses_the_522_bridge : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in InsufficientlyProtectedCredentials
      (DataProtectionProtocol.credentials (representedOutput .publicEncoding)
        {storedRequest with authorized := []}) ()
) :=
CWE.PasswordRepresentationExamples.recovered_password_with_explicit_unauthorized_observation_uses_the_522_bridge

end VulnologyTests.Proofs.PasswordRepresentationExamples
