import VulnologyExamples.CookieCleartextExamples

namespace VulnologyTests.Proofs.CookieCleartextExamples

theorem cookie_cleartext_encrypted_choice_really_encrypts : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (choice : Representation) (information : Nat),
DataProtectionProtocol.encrypted (represent (encryptedChoice key choice) information)
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.encrypted_choice_really_encrypts

theorem cookie_cleartext_adapter_preserves_unknown_representation : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (source : CookieSource)
    (unknown : source.representation = none),
(adaptSource key source).representation = none
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.adapter_preserves_unknown_representation

theorem cookie_cleartext_adapter_keeps_the_actual_expression_values_and_expiration : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (source : CookieSource),
(adaptSource key source).expression = source.expression ∧
    (adaptSource key source).values = source.values ∧
    (adaptSource key source).expiration = source.expiration ∧
    (adaptSource key source).attributes = source.attributes ∧
    (adaptSource key source).cookie = source.cookie ∧
    (adaptSource key source).context = source.context
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.adapter_keeps_the_actual_expression_values_and_expiration

theorem cookie_cleartext_adapted_actual_issue_is_encrypted : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ {key policy now version source packet}
    (actual : BrowserStorageRuntime.cookie false policy now version (adaptSource key source) = .ok packet),
packetEncrypted packet = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.adapted_actual_issue_is_encrypted

theorem cookie_cleartext_actual_cleartext_cookie_satisfies_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (execution : Execution) (cookie : Cookie)
    (carrier : Carrier) (information : Nat)
    (stored : cookieProduced execution cookie) (present : carrier ∈ cookie.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (clear : DataProtectionProtocol.cleartext carrier),
CleartextSensitiveCookie (currentModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.actual_cleartext_cookie_satisfies_315

theorem cookie_cleartext_actual_historical_cleartext_cookie_satisfies_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (execution : Execution) (occurrence : Nat)
    (cookie : Cookie) (carrier : Carrier) (information : Nat)
    (committed : execution.result.state.trace[occurrence]? = some (.cookieStored cookie))
    (present : carrier ∈ cookie.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (clear : DataProtectionProtocol.cleartext carrier),
CleartextSensitiveCookie (historicalModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.actual_historical_cleartext_cookie_satisfies_315

theorem cookie_cleartext_encrypted_actual_events_exclude_current_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (execution : Execution)
    (safe : execution.result.state.trace.all eventEncrypted = true),
¬ CleartextSensitiveCookie (currentModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.encrypted_actual_events_exclude_current_315

theorem cookie_cleartext_encrypted_actual_events_exclude_every_historical_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (execution : Execution)
    (safe : execution.result.state.trace.all eventEncrypted = true) (occurrence : Nat),
¬ CleartextSensitiveCookie (historicalModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.encrypted_actual_events_exclude_every_historical_315

theorem cookie_cleartext_adapted_actual_run_keeps_packets_and_complete_trace_encrypted : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (policy : Policy) (commands : List Command) (state : BrowserStorageRuntime.State)
    (prior : EncryptedState state),
EncryptedState (run false policy state (commands.map (adaptCommand key))).state
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.adapted_actual_run_keeps_packets_and_complete_trace_encrypted

theorem cookie_cleartext_repaired_evaluation_encrypts_its_actual_packets_and_events : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (request : Request),
EncryptedState (evaluate key true request).state
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.repaired_evaluation_encrypts_its_actual_packets_and_events

theorem cookie_cleartext_repaired_actual_execution_excludes_current_and_every_historical_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key : Nat) (request : Request) (policy : Policy) (bound : request.policy = some policy),
¬ CleartextSensitiveCookie (currentModel (execution key true request policy bound)) () ∧
    (∀ occurrence, ¬ CleartextSensitiveCookie (historicalModel (execution key true request policy bound)) occurrence) ∧
    (execution key true request policy bound).result.state.packets.all packetEncrypted = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.repaired_actual_execution_excludes_current_and_every_historical_315

theorem cookie_cleartext_every_result_retains_the_full_prior_audit : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (key repair request history),
(execute key repair request history).2 =
      history ++ [⟨request.occurrence,summarize (evaluate key repair request)⟩]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextRuntime.every_result_retains_the_full_prior_audit

theorem cookie_cleartext_actual_clear_session_cookie_is_315_but_not_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CleartextSensitiveCookie (currentModel sessionRun) () ∧
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel sessionRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.actual_clear_session_cookie_is_315_but_not_539

theorem cookie_cleartext_actual_clear_persistent_cookie_has_both_315_and_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CleartextSensitiveCookie (currentModel persistentRun) () ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel persistentRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.actual_clear_persistent_cookie_has_both_315_and_539

theorem cookie_cleartext_actual_sealed_persistent_cookie_has_539_but_not_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in SensitiveInformationInPersistentCookie (persistentCookieModel sealedRun) () ∧
    ¬ CleartextSensitiveCookie (currentModel sealedRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.actual_sealed_persistent_cookie_has_539_but_not_315

theorem cookie_cleartext_repairing_315_preserves_the_actual_persistent_539_cookie : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel repairedPersistentRun) () ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel repairedPersistentRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.repairing_315_preserves_the_actual_persistent_539_cookie

theorem cookie_cleartext_public_encoding_is_still_cleartext_as_the_terminology_note_requires : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CleartextSensitiveCookie (currentModel encodedRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.public_encoding_is_still_cleartext_as_the_terminology_note_requires

theorem cookie_cleartext_weak_encryption_is_not_cleartext_without_claiming_confidentiality : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel weakRun) () ∧
    DataProtectionProtocol.recoverableWith [] 1 (.weakCipher 777) 777
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.weak_encryption_is_not_cleartext_without_claiming_confidentiality

theorem cookie_cleartext_nonsensitive_clear_cookie_is_a_legal_non_315_case : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in publicRun.result.outcome = .done ∧ ¬ CleartextSensitiveCookie (currentModel publicRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.nonsensitive_clear_cookie_is_a_legal_non_315_case

theorem cookie_cleartext_a_setter_and_header_without_a_real_cookie_store_has_no_current_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in headerRun.result.state.packets.length = 1 ∧
    ¬ CleartextSensitiveCookie (currentModel headerRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.a_setter_and_header_without_a_real_cookie_store_has_no_current_315

theorem cookie_cleartext_deletion_clears_current_315_without_erasing_the_actual_historical_occurrence : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel deletedRun) () ∧
    CleartextSensitiveCookie (historicalModel deletedRun) 5
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.deletion_clears_current_315_without_erasing_the_actual_historical_occurrence

theorem cookie_cleartext_actual_expiry_clears_current_315_but_retains_the_prior_persistent_snapshot : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel expiredRun) () ∧
    CleartextSensitiveCookie (historicalModel expiredRun) 5
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.actual_expiry_clears_current_315_but_retains_the_prior_persistent_snapshot

theorem cookie_cleartext_a_real_restart_clears_session_storage_but_not_its_historical_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel restartedSessionRun) () ∧
    CleartextSensitiveCookie (historicalModel restartedSessionRun) 5
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.a_real_restart_clears_session_storage_but_not_its_historical_315

theorem cookie_cleartext_repaired_storage_read_and_recovery_succeed_with_real_key_knowledge : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true recoveryRequest).outcome = .done ∧
    (evaluateRequest true recoveryRequest).state.trace.getLast? = some (.recovered (.cookie 200) 1 [777])
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.repaired_storage_read_and_recovery_succeed_with_real_key_knowledge

theorem cookie_cleartext_unknown_required_keys_are_retained_after_the_real_repaired_store_and_read : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true missingKeyRequest).outcome = .error .unknownKeys ∧
    (evaluateRequest true missingKeyRequest).state.now = some 100
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.unknown_required_keys_are_retained_after_the_real_repaired_store_and_read

theorem cookie_cleartext_unknown_representation_and_expiry_remain_the_original_typed_errors : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true (program cookiePolicy [.issue {clearSession with representation := none}])).outcome = .error .unknownRepresentation ∧
    (evaluateRequest true (program cookiePolicy [.issue {clearSession with expiration := none}])).outcome = .error .unknownExpiration
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.unknown_representation_and_expiry_remain_the_original_typed_errors

theorem cookie_cleartext_repair_keeps_delete_legal_without_writer_clock_or_key_recovery_metadata : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true (program {cookiePolicy with now := none,capacity := none,knownKeys := none}
      (cookieFlow {clearSession with expiration := some [.maxAge 0]}))).outcome = .done ∧
    (evaluateRequest true (program {cookiePolicy with now := none,capacity := none,knownKeys := none}
      (cookieFlow {clearSession with expiration := some [.maxAge 0]}))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.repair_keeps_delete_legal_without_writer_clock_or_key_recovery_metadata

theorem cookie_cleartext_repaired_writer_failure_keeps_the_real_partial_store_first_error_and_stopped_suffix : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true partialRequest).state.entries = [.cookie sealedSessionEntry] ∧
    (evaluateRequest true partialRequest).outcome = .error .writerFull ∧
    (evaluateRequest true partialRequest).state.trace.getLast? = some (.failed .writerFull) ∧
    (evaluateRequest true partialRequest).state.now = some 100
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.repaired_writer_failure_keeps_the_real_partial_store_first_error_and_stopped_suffix

theorem cookie_cleartext_a_later_real_writer_failure_keeps_the_prior_cleartext_cookie_and_315 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in partialRun.result.outcome = .error .writerFull ∧
    partialRun.result.state.now = some 100 ∧
    CleartextSensitiveCookie (currentModel partialRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.a_later_real_writer_failure_keeps_the_prior_cleartext_cookie_and_315

theorem cookie_cleartext_all_finite_legal_programs_really_succeed_after_repair : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (scenario : Legal),
(evaluateRequest true (legalProgram scenario)).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.all_finite_legal_programs_really_succeed_after_repair

theorem cookie_cleartext_arbitrary_old_audit_is_retained_even_when_the_new_execution_partially_fails : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ∀ (history : List Audit),
(CookieCleartextRuntime.execute 50 true partialRequest history).2 =
      history ++ [⟨90,⟨.error .writerFull,[
        .attempt .issue,.issued .session,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.cookieStored false,
        .attempt .issue,.issued .session,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.failed .writerFull]⟩⟩]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in CWE.CookieCleartextExamples.arbitrary_old_audit_is_retained_even_when_the_new_execution_partially_fails

end VulnologyTests.Proofs.CookieCleartextExamples
