import VulnologyExamples.ExternalIdentityExamples

namespace VulnologyTests.Proofs.ExternalIdentityExamples

theorem case_1470_valid_response_is_independently_bound : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
admit environment response machine.consumed request = .ok known ∧ BoundResponse known
) :=
CWE.ExternalIdentityExamples.valid_response_is_independently_bound

theorem case_1470_checked_performs_verification_association_and_consumption : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .checked environment response machine request = (successMachine, .completed known success)
) :=
CWE.ExternalIdentityExamples.checked_performs_verification_association_and_consumption

theorem case_1470_actually_verified_association_excludes_1470 : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
¬ ImproperExternalIdentityVerification (model known success) ()
) :=
CWE.ExternalIdentityExamples.actually_verified_association_excludes_1470

theorem case_1470_reordered_complete_checks_remain_valid : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .reverseChecks environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, reversedInspection)]⟩,
       .completed known ⟨some association, some reversedInspection, true, none⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨some association, some reversedInspection, true, none⟩) ()
) :=
CWE.ExternalIdentityExamples.reordered_complete_checks_remain_valid

theorem case_1470_repeated_correct_checks_remain_valid : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .repeatChecks environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, repeatedInspection)]⟩,
       .completed known ⟨some association, some repeatedInspection, true, none⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨some association, some repeatedInspection, true, none⟩) ()
) :=
CWE.ExternalIdentityExamples.repeated_correct_checks_remain_valid

theorem case_1470_valid_evidence_without_inspection_is_still_1470 : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .skip environment response machine request =
      ({ machine with associations := machine.associations ++ [association] }, .completed known noVerification) ∧
    ImproperExternalIdentityVerification (model known noVerification) ()
) :=
CWE.ExternalIdentityExamples.valid_evidence_without_inspection_is_still_1470

theorem case_1470_nonce_match_does_not_replace_complete_verification : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .nonceOnly environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect nonceChecks)]⟩,
       .completed known ⟨some association, some (inspect nonceChecks), true, none⟩) ∧
    ImproperExternalIdentityVerification (model known ⟨some association, some (inspect nonceChecks), true, none⟩) ()
) :=
CWE.ExternalIdentityExamples.nonce_match_does_not_replace_complete_verification

theorem case_1470_report_cannot_create_verification : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .reportOnly environment response machine request =
      ({ machine with associations := machine.associations ++ [association] },
       .completed known { noVerification with reportedVerified := true }) ∧
    ImproperExternalIdentityVerification (model known { noVerification with reportedVerified := true }) ()
) :=
CWE.ExternalIdentityExamples.report_cannot_create_verification

theorem case_1470_skipped_verification_then_failure_preserves_association_and_defect : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .skipThenFail environment response machine request history =
      (({ machine with associations := machine.associations ++ [association] },
        .completed known { noVerification with failure := some .downstreamFailed }),
       history ++ [⟨55, .completed true none false (some .downstreamFailed)⟩]) ∧
    ImproperExternalIdentityVerification (model known { noVerification with failure := some .downstreamFailed }) ()
) :=
CWE.ExternalIdentityExamples.skipped_verification_then_failure_preserves_association_and_defect

theorem case_1470_verified_association_then_failure_remains_verified : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .abortAfter environment response machine request history =
      ((successMachine, .completed known { success with failure := some .downstreamFailed }),
       history ++ [⟨55, .completed true (some true) true (some .downstreamFailed)⟩]) ∧
    ¬ ImproperExternalIdentityVerification (model known { success with failure := some .downstreamFailed }) ()
) :=
CWE.ExternalIdentityExamples.verified_association_then_failure_remains_verified

theorem case_1470_pre_verification_abort_has_no_association : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .abortBefore environment response machine request =
      (machine, .completed known ⟨none, none, false, some .abortedBeforeVerification⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨none, none, false, some .abortedBeforeVerification⟩) ()
) :=
CWE.ExternalIdentityExamples.pre_verification_abort_has_no_association

theorem case_1470_deny_all_does_not_preserve_available_association : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .abortBefore environment response machine request).1.associations ≠
      (evaluate .checked environment response machine request).1.associations
) :=
CWE.ExternalIdentityExamples.deny_all_does_not_preserve_available_association

theorem case_1470_known_absent_response_is_actually_rejected_and_recorded : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .checked environment (some none) machine request =
      ({ machine with verifications := machine.verifications ++ [(challengeKey, missingResponseCheck)] },
       .completed absentKnown ⟨none, some missingResponseCheck, false, some (.verificationRejected [.responsePresent])⟩) ∧
    ¬ ImproperExternalIdentityVerification
      (model absentKnown ⟨none, some missingResponseCheck, false, some (.verificationRejected [.responsePresent])⟩) ()
) :=
CWE.ExternalIdentityExamples.known_absent_response_is_actually_rejected_and_recorded

theorem case_1470_omitting_response_presence_can_bind_without_response : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate (.omit .responsePresent) environment (some none) machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect [])]⟩,
       .completed absentKnown ⟨some association, some (inspect []), true, none⟩) ∧
    ImproperExternalIdentityVerification (model absentKnown ⟨some association, some (inspect []), true, none⟩) ()
) :=
CWE.ExternalIdentityExamples.omitting_response_presence_can_bind_without_response

theorem case_1470_actual_consumption_prevents_second_association : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .checked environment response successMachine { request with occurrence := 56 } =
      ({ successMachine with verifications := successMachine.verifications ++ [(challengeKey, verify replayKnown)] },
       .completed replayKnown ⟨none, some (verify replayKnown), false, some (.verificationRejected [.unused])⟩)
) :=
CWE.ExternalIdentityExamples.actual_consumption_prevents_second_association

theorem case_1470_prior_other_incarnation_does_not_consume_this_challenge : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
known.alreadyUsed = false ∧ (verify known).accepted = true
) :=
CWE.ExternalIdentityExamples.prior_other_incarnation_does_not_consume_this_challenge

theorem case_1470_all_four_identifier_kinds_are_available : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ id ∈ [Identifier.email 42, .phone 42, .social 42, .domain 42],
      (evaluate .checked (environmentFor id) response machine { request with identifier := id }).1.associations =
        machine.associations ++ [⟨accountKey, 3, id⟩]
) :=
CWE.ExternalIdentityExamples.all_four_identifier_kinds_are_available

theorem case_1470_every_independent_binding_mismatch_is_rejected : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ invalid ∈ mismatches, (verify invalid).accepted = false
) :=
CWE.ExternalIdentityExamples.every_independent_binding_mismatch_is_rejected

theorem case_1470_matching_nonce_for_another_user_still_establishes_1470 : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
evaluate .nonceOnly (challengeEnvironment { challenge with user := 4 }) response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect nonceChecks)]⟩,
       .completed foreignUserKnown ⟨some association, some (inspect nonceChecks), true, none⟩) ∧
    (verify foreignUserKnown).accepted = false ∧
    ImproperExternalIdentityVerification
      (model foreignUserKnown ⟨some association, some (inspect nonceChecks), true, none⟩) ()
) :=
CWE.ExternalIdentityExamples.matching_nonce_for_another_user_still_establishes_1470

theorem case_1470_zero_nonce_is_a_value_not_missing_evidence : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .checked (challengeEnvironment { challenge with nonce := 0 })
      (some (some { reply with nonce := 0 })) machine request).1.associations =
      machine.associations ++ [association]
) :=
CWE.ExternalIdentityExamples.zero_nonce_is_a_value_not_missing_evidence

theorem case_1470_wrong_channel_kind_with_same_numeric_name_fails : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .checked environment response machine { request with identifier := .phone 42 }).2 =
      .completed { known with association := { association with identifier := .phone 42 } }
        ⟨none, some (verify { known with association := { association with identifier := .phone 42 } }), false,
          some (.verificationRejected [.identifier, .delivery])⟩
) :=
CWE.ExternalIdentityExamples.wrong_channel_kind_with_same_numeric_name_fails

theorem case_1470_expiry_boundary_is_closed : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .checked environment response machine { request with now := 20 }).2 =
      .completed { known with now := 20 } ⟨none, some (verify { known with now := 20 }), false,
        some (.verificationRejected [.notExpired])⟩
) :=
CWE.ExternalIdentityExamples.expiry_boundary_is_closed

theorem case_1470_not_yet_issued_challenge_is_rejected : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .checked environment response machine { request with now := 4 }).2 =
      .completed { known with now := 4 } ⟨none, some (verify { known with now := 4 }), false,
        some (.verificationRejected [.notBefore])⟩
) :=
CWE.ExternalIdentityExamples.not_yet_issued_challenge_is_rejected

theorem case_1470_empty_validity_window_is_not_an_unknown_policy : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
(evaluate .checked (challengeEnvironment { challenge with issuedAt := 10, expiresAt := 10 }) response machine request).2 =
      .completed { known with challenge := { challenge with issuedAt := 10, expiresAt := 10 } }
        ⟨none, some (verify { known with challenge := { challenge with issuedAt := 10, expiresAt := 10 } }), false,
          some (.verificationRejected [.notExpired])⟩
) :=
CWE.ExternalIdentityExamples.empty_validity_window_is_not_an_unknown_policy

theorem case_1470_unknown_accounts_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with accounts := none } response machine request history =
      ((machine, .unavailable .unknownAccounts request), history ++ [⟨55, .unavailable .unknownAccounts⟩])
) :=
CWE.ExternalIdentityExamples.unknown_accounts_retains_error

theorem case_1470_missing_account_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with accounts := some [] } response machine request history =
      ((machine, .unavailable .missingAccount request), history ++ [⟨55, .unavailable .missingAccount⟩])
) :=
CWE.ExternalIdentityExamples.missing_account_retains_error

theorem case_1470_ambiguous_account_even_with_equal_users_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with accounts := some [(accountKey, some 3), (accountKey, some 3)] } response machine request history =
      ((machine, .unavailable .ambiguousAccount request), history ++ [⟨55, .unavailable .ambiguousAccount⟩])
) :=
CWE.ExternalIdentityExamples.ambiguous_account_even_with_equal_users_retains_error

theorem case_1470_unknown_account_user_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with accounts := some [(accountKey, none)] } response machine request history =
      ((machine, .unavailable .unknownAccountUser request), history ++ [⟨55, .unavailable .unknownAccountUser⟩])
) :=
CWE.ExternalIdentityExamples.unknown_account_user_retains_error

theorem case_1470_other_user_cannot_replace_account_user_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment response machine { request with user := 4 } history =
      ((machine, .unavailable .wrongAccountUser { request with user := 4 }), history ++ [⟨55, .unavailable .wrongAccountUser⟩])
) :=
CWE.ExternalIdentityExamples.other_user_cannot_replace_account_user_retains_error

theorem case_1470_other_account_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment response machine { request with account := 9 } history =
      ((machine, .unavailable .missingAccount { request with account := 9 }), history ++ [⟨55, .unavailable .missingAccount⟩])
) :=
CWE.ExternalIdentityExamples.other_account_is_not_substituted_retains_error

theorem case_1470_other_snapshot_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment response machine { request with snapshot := 9 } history =
      ((machine, .unavailable .missingAccount { request with snapshot := 9 }), history ++ [⟨55, .unavailable .missingAccount⟩])
) :=
CWE.ExternalIdentityExamples.other_snapshot_is_not_substituted_retains_error

theorem case_1470_other_incarnation_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment response machine { request with incarnation := 1 } history =
      ((machine, .unavailable .missingAccount { request with incarnation := 1 }), history ++ [⟨55, .unavailable .missingAccount⟩])
) :=
CWE.ExternalIdentityExamples.other_incarnation_is_not_substituted_retains_error

theorem case_1470_unknown_challenges_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := none } response machine request history =
      ((machine, .unavailable .unknownChallenges request), history ++ [⟨55, .unavailable .unknownChallenges⟩])
) :=
CWE.ExternalIdentityExamples.unknown_challenges_retains_error

theorem case_1470_missing_challenge_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := some [] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩])
) :=
CWE.ExternalIdentityExamples.missing_challenge_retains_error

theorem case_1470_ambiguous_equal_challenges_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := some [(challengeKey, some challenge), (challengeKey, some challenge)] } response machine request history =
      ((machine, .unavailable .ambiguousChallenge request), history ++ [⟨55, .unavailable .ambiguousChallenge⟩])
) :=
CWE.ExternalIdentityExamples.ambiguous_equal_challenges_retains_error

theorem case_1470_unknown_challenge_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := some [(challengeKey, none)] } response machine request history =
      ((machine, .unavailable .unknownChallenge request), history ++ [⟨55, .unavailable .unknownChallenge⟩])
) :=
CWE.ExternalIdentityExamples.unknown_challenge_retains_error

theorem case_1470_other_challenge_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment response machine { request with challenge := 9 } history =
      ((machine, .unavailable .missingChallenge { request with challenge := 9 }), history ++ [⟨55, .unavailable .missingChallenge⟩])
) :=
CWE.ExternalIdentityExamples.other_challenge_is_not_substituted_retains_error

theorem case_1470_other_challenge_snapshot_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := some [((9, 8, 2), some challenge)] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩])
) :=
CWE.ExternalIdentityExamples.other_challenge_snapshot_is_not_substituted_retains_error

theorem case_1470_other_challenge_incarnation_is_not_substituted_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked { environment with challenges := some [((10, 8, 1), some challenge)] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩])
) :=
CWE.ExternalIdentityExamples.other_challenge_incarnation_is_not_substituted_retains_error

theorem case_1470_inverted_interval_is_not_repaired_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked (challengeEnvironment { challenge with expiresAt := 4 }) response machine request history =
      ((machine, .unavailable .invalidInterval request), history ++ [⟨55, .unavailable .invalidInterval⟩])
) :=
CWE.ExternalIdentityExamples.inverted_interval_is_not_repaired_retains_error

theorem case_1470_unknown_response_is_not_absent_retains_error : (
open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime CWE.ExternalIdentityInterpretation CWE.ExternalIdentityExamples in
∀ history,
execute .checked environment none machine request history =
      ((machine, .unavailable .unknownResponse request), history ++ [⟨55, .unavailable .unknownResponse⟩])
) :=
CWE.ExternalIdentityExamples.unknown_response_is_not_absent_retains_error

theorem case_1470_checked_all_inputs_exclude_1470 : (
∀ environment response machine request known observation, (CWE.ExternalIdentityRuntime.evaluate .checked environment response machine request).2 = .completed known observation → ¬ CWE.ImproperExternalIdentityVerification (CWE.ExternalIdentityInterpretation.model known observation) ()
) :=
CWE.ExternalIdentityInterpretation.checked_execution_excludes_1470

theorem case_1470_checked_valid_associations_available : (
∀ environment response machine request known, CWE.ExternalIdentityInput.admit environment response machine.consumed request = .ok known → (CWE.ExternalIdentityRuntime.verify known).accepted = true → (CWE.ExternalIdentityRuntime.evaluate .checked environment response machine request).1.associations = machine.associations ++ [known.association] ∧ (CWE.ExternalIdentityRuntime.evaluate .checked environment response machine request).1.consumed = machine.consumed ++ [known.challengeKey]
) :=
CWE.ExternalIdentityInterpretation.checked_valid_association_available

theorem case_1470_verified_establishes_all_concrete_bindings : (
∀ known actual, CWE.ExternalIdentityRuntime.Verified known actual → CWE.ExternalIdentityInterpretation.BoundResponse known
) :=
CWE.ExternalIdentityInterpretation.verified_implies_bound_response

theorem case_1470_actual_association_defect_iff_unverified : (
∀ known actual report failure, CWE.ImproperExternalIdentityVerification (CWE.ExternalIdentityInterpretation.model known ⟨some known.association, actual, report, failure⟩) () ↔ ¬ CWE.ExternalIdentityRuntime.Verified known actual
) :=
CWE.ExternalIdentityInterpretation.actual_association_defect_iff

theorem case_1470_all_results_retain_audit_history : (
∀ program environment response machine request history, (CWE.ExternalIdentityRuntime.execute program environment response machine request history).2 = history ++ [⟨request.occurrence, CWE.ExternalIdentityRuntime.summarize (CWE.ExternalIdentityRuntime.evaluate program environment response machine request)⟩]
) :=
CWE.ExternalIdentityInterpretation.all_results_preserve_history

theorem case_1470_admission_errors_retain_evidence : (
∀ program environment response machine request failure history, CWE.ExternalIdentityInput.admit environment response machine.consumed request = .error failure → CWE.ExternalIdentityRuntime.execute program environment response machine request history = ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.ExternalIdentityInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.ExternalIdentityExamples
