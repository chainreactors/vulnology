import Vulnology.CWE.ExternalIdentityInterpretation

namespace CWE.ExternalIdentityExamples

open ExternalIdentityInput ExternalIdentityRuntime ExternalIdentityInterpretation

abbrev accountKey : Key := (10, 7, 2)
abbrev challengeKey : Key := (10, 8, 2)
abbrev oldKey : Key := (9, 8, 1)
abbrev identifier : Identifier := .email 42
abbrev challenge : Challenge := ⟨7, 3, identifier, some identifier, 99, 5, 20⟩
abbrev reply : Reply := ⟨challengeKey, 3, 99⟩
abbrev response : Option (Option Reply) := some (some reply)
abbrev request : Request := ⟨55, 10, 7, 3, identifier, 2, 8, 10⟩
abbrev environment : Environment := ⟨some [(accountKey, some 3)], some [(challengeKey, some challenge)]⟩
abbrev association : Association := ⟨accountKey, 3, identifier⟩
abbrev known : Known := ⟨association, challengeKey, challenge, 10, some reply, false⟩
abbrev machine : Machine := ⟨[⟨(9, 7, 1), 3, .phone 8⟩], [oldKey], [(oldKey, ⟨[(.nonce, false)], false⟩)]⟩
abbrev successMachine : Machine :=
  ⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
    machine.verifications ++ [(challengeKey, verify known)]⟩
abbrev success : Observation := ⟨some association, some (verify known), true, none⟩
abbrev noVerification : Observation := ⟨some association, none, false, none⟩
abbrev nonceChecks : List (Check × Bool) := [(.responsePresent, true), (.nonce, true)]

theorem valid_response_is_independently_bound :
    admit environment response machine.consumed request = .ok known ∧ BoundResponse known :=
  ⟨rfl, verified_implies_bound_response known (some (verify known)) (complete_verification_is_verified _ rfl)⟩

theorem checked_performs_verification_association_and_consumption :
    evaluate .checked environment response machine request = (successMachine, .completed known success) := rfl

theorem actually_verified_association_excludes_1470 :
    ¬ ImproperExternalIdentityVerification (model known success) () := by
  rw [actual_association_defect_iff]
  exact fun absent => absent (complete_verification_is_verified _ rfl)

abbrev reversedInspection : Verification := inspect (fullChecks known).reverse
abbrev repeatedInspection : Verification := inspect (fullChecks known ++ fullChecks known)

theorem reordered_complete_checks_remain_valid :
    evaluate .reverseChecks environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, reversedInspection)]⟩,
       .completed known ⟨some association, some reversedInspection, true, none⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨some association, some reversedInspection, true, none⟩) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  exact fun absent => absent (by decide)

theorem repeated_correct_checks_remain_valid :
    evaluate .repeatChecks environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, repeatedInspection)]⟩,
       .completed known ⟨some association, some repeatedInspection, true, none⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨some association, some repeatedInspection, true, none⟩) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  exact fun absent => absent (by decide)

theorem valid_evidence_without_inspection_is_still_1470 :
    evaluate .skip environment response machine request =
      ({ machine with associations := machine.associations ++ [association] }, .completed known noVerification) ∧
    ImproperExternalIdentityVerification (model known noVerification) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

theorem nonce_match_does_not_replace_complete_verification :
    evaluate .nonceOnly environment response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect nonceChecks)]⟩,
       .completed known ⟨some association, some (inspect nonceChecks), true, none⟩) ∧
    ImproperExternalIdentityVerification (model known ⟨some association, some (inspect nonceChecks), true, none⟩) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

theorem report_cannot_create_verification :
    evaluate .reportOnly environment response machine request =
      ({ machine with associations := machine.associations ++ [association] },
       .completed known { noVerification with reportedVerified := true }) ∧
    ImproperExternalIdentityVerification (model known { noVerification with reportedVerified := true }) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

theorem skipped_verification_then_failure_preserves_association_and_defect (history) :
    execute .skipThenFail environment response machine request history =
      (({ machine with associations := machine.associations ++ [association] },
        .completed known { noVerification with failure := some .downstreamFailed }),
       history ++ [⟨55, .completed true none false (some .downstreamFailed)⟩]) ∧
    ImproperExternalIdentityVerification (model known { noVerification with failure := some .downstreamFailed }) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

theorem verified_association_then_failure_remains_verified (history) :
    execute .abortAfter environment response machine request history =
      ((successMachine, .completed known { success with failure := some .downstreamFailed }),
       history ++ [⟨55, .completed true (some true) true (some .downstreamFailed)⟩]) ∧
    ¬ ImproperExternalIdentityVerification (model known { success with failure := some .downstreamFailed }) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  exact fun absent => absent (complete_verification_is_verified _ rfl)

theorem pre_verification_abort_has_no_association :
    evaluate .abortBefore environment response machine request =
      (machine, .completed known ⟨none, none, false, some .abortedBeforeVerification⟩) ∧
    ¬ ImproperExternalIdentityVerification (model known ⟨none, none, false, some .abortedBeforeVerification⟩) () :=
  ⟨rfl, no_association_excludes_1470 _ _ _ _⟩

theorem deny_all_does_not_preserve_available_association :
    (evaluate .abortBefore environment response machine request).1.associations ≠
      (evaluate .checked environment response machine request).1.associations := by decide

abbrev absentKnown : Known := { known with response := none }
abbrev missingResponseCheck : Verification := ⟨[(.responsePresent, false)], false⟩

theorem known_absent_response_is_actually_rejected_and_recorded :
    evaluate .checked environment (some none) machine request =
      ({ machine with verifications := machine.verifications ++ [(challengeKey, missingResponseCheck)] },
       .completed absentKnown ⟨none, some missingResponseCheck, false, some (.verificationRejected [.responsePresent])⟩) ∧
    ¬ ImproperExternalIdentityVerification
      (model absentKnown ⟨none, some missingResponseCheck, false, some (.verificationRejected [.responsePresent])⟩) () :=
  ⟨rfl, no_association_excludes_1470 _ _ _ _⟩

theorem omitting_response_presence_can_bind_without_response :
    evaluate (.omit .responsePresent) environment (some none) machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect [])]⟩,
       .completed absentKnown ⟨some association, some (inspect []), true, none⟩) ∧
    ImproperExternalIdentityVerification (model absentKnown ⟨some association, some (inspect []), true, none⟩) () := by
  refine ⟨rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

abbrev replayKnown : Known := { known with alreadyUsed := true }

theorem actual_consumption_prevents_second_association :
    evaluate .checked environment response successMachine { request with occurrence := 56 } =
      ({ successMachine with verifications := successMachine.verifications ++ [(challengeKey, verify replayKnown)] },
       .completed replayKnown ⟨none, some (verify replayKnown), false, some (.verificationRejected [.unused])⟩) := rfl

theorem prior_other_incarnation_does_not_consume_this_challenge :
    known.alreadyUsed = false ∧ (verify known).accepted = true := ⟨rfl, rfl⟩

def environmentFor (id : Identifier) : Environment :=
  { environment with challenges := some [(challengeKey, some { challenge with identifier := id, deliveredTo := some id })] }

theorem all_four_identifier_kinds_are_available :
    ∀ id ∈ [Identifier.email 42, .phone 42, .social 42, .domain 42],
      (evaluate .checked (environmentFor id) response machine { request with identifier := id }).1.associations =
        machine.associations ++ [⟨accountKey, 3, id⟩] := by decide

def challengeEnvironment (value : Challenge) : Environment :=
  { environment with challenges := some [(challengeKey, some value)] }

abbrev mismatches : List Known := [
  { known with challenge := { challenge with account := 8 } },
  { known with challenge := { challenge with user := 4 } },
  { known with challenge := { challenge with identifier := .domain 42 } },
  { known with challenge := { challenge with deliveredTo := none } },
  { known with challenge := { challenge with deliveredTo := some (.phone 42) } },
  { known with response := some { reply with challenge := (9, 8, 2) } },
  { known with response := some { reply with challenge := (10, 9, 2) } },
  { known with response := some { reply with challenge := (10, 8, 1) } },
  { known with response := some { reply with user := 4 } },
  { known with response := some { reply with nonce := 100 } },
  { known with now := 4 }, { known with now := 20 }, { known with alreadyUsed := true }]

theorem every_independent_binding_mismatch_is_rejected :
    ∀ invalid ∈ mismatches, (verify invalid).accepted = false := by decide

abbrev foreignUserKnown : Known := { known with challenge := { challenge with user := 4 } }

theorem matching_nonce_for_another_user_still_establishes_1470 :
    evaluate .nonceOnly (challengeEnvironment { challenge with user := 4 }) response machine request =
      (⟨machine.associations ++ [association], machine.consumed ++ [challengeKey],
        machine.verifications ++ [(challengeKey, inspect nonceChecks)]⟩,
       .completed foreignUserKnown ⟨some association, some (inspect nonceChecks), true, none⟩) ∧
    (verify foreignUserKnown).accepted = false ∧
    ImproperExternalIdentityVerification
      (model foreignUserKnown ⟨some association, some (inspect nonceChecks), true, none⟩) () := by
  refine ⟨rfl, rfl, ?_⟩
  rw [actual_association_defect_iff]
  decide

theorem zero_nonce_is_a_value_not_missing_evidence :
    (evaluate .checked (challengeEnvironment { challenge with nonce := 0 })
      (some (some { reply with nonce := 0 })) machine request).1.associations =
      machine.associations ++ [association] := rfl

theorem wrong_channel_kind_with_same_numeric_name_fails :
    (evaluate .checked environment response machine { request with identifier := .phone 42 }).2 =
      .completed { known with association := { association with identifier := .phone 42 } }
        ⟨none, some (verify { known with association := { association with identifier := .phone 42 } }), false,
          some (.verificationRejected [.identifier, .delivery])⟩ := rfl

theorem expiry_boundary_is_closed :
    (evaluate .checked environment response machine { request with now := 20 }).2 =
      .completed { known with now := 20 } ⟨none, some (verify { known with now := 20 }), false,
        some (.verificationRejected [.notExpired])⟩ := rfl

theorem not_yet_issued_challenge_is_rejected :
    (evaluate .checked environment response machine { request with now := 4 }).2 =
      .completed { known with now := 4 } ⟨none, some (verify { known with now := 4 }), false,
        some (.verificationRejected [.notBefore])⟩ := rfl

theorem empty_validity_window_is_not_an_unknown_policy :
    (evaluate .checked (challengeEnvironment { challenge with issuedAt := 10, expiresAt := 10 }) response machine request).2 =
      .completed { known with challenge := { challenge with issuedAt := 10, expiresAt := 10 } }
        ⟨none, some (verify { known with challenge := { challenge with issuedAt := 10, expiresAt := 10 } }), false,
          some (.verificationRejected [.notExpired])⟩ := rfl

theorem unknown_accounts_retains_error (history) :
    execute .checked { environment with accounts := none } response machine request history =
      ((machine, .unavailable .unknownAccounts request), history ++ [⟨55, .unavailable .unknownAccounts⟩]) := rfl

theorem missing_account_retains_error (history) :
    execute .checked { environment with accounts := some [] } response machine request history =
      ((machine, .unavailable .missingAccount request), history ++ [⟨55, .unavailable .missingAccount⟩]) := rfl

theorem ambiguous_account_even_with_equal_users_retains_error (history) :
    execute .checked { environment with accounts := some [(accountKey, some 3), (accountKey, some 3)] } response machine request history =
      ((machine, .unavailable .ambiguousAccount request), history ++ [⟨55, .unavailable .ambiguousAccount⟩]) := rfl

theorem unknown_account_user_retains_error (history) :
    execute .checked { environment with accounts := some [(accountKey, none)] } response machine request history =
      ((machine, .unavailable .unknownAccountUser request), history ++ [⟨55, .unavailable .unknownAccountUser⟩]) := rfl

theorem other_user_cannot_replace_account_user_retains_error (history) :
    execute .checked environment response machine { request with user := 4 } history =
      ((machine, .unavailable .wrongAccountUser { request with user := 4 }), history ++ [⟨55, .unavailable .wrongAccountUser⟩]) := rfl

theorem other_account_is_not_substituted_retains_error (history) :
    execute .checked environment response machine { request with account := 9 } history =
      ((machine, .unavailable .missingAccount { request with account := 9 }), history ++ [⟨55, .unavailable .missingAccount⟩]) := rfl

theorem other_snapshot_is_not_substituted_retains_error (history) :
    execute .checked environment response machine { request with snapshot := 9 } history =
      ((machine, .unavailable .missingAccount { request with snapshot := 9 }), history ++ [⟨55, .unavailable .missingAccount⟩]) := rfl

theorem other_incarnation_is_not_substituted_retains_error (history) :
    execute .checked environment response machine { request with incarnation := 1 } history =
      ((machine, .unavailable .missingAccount { request with incarnation := 1 }), history ++ [⟨55, .unavailable .missingAccount⟩]) := rfl

theorem unknown_challenges_retains_error (history) :
    execute .checked { environment with challenges := none } response machine request history =
      ((machine, .unavailable .unknownChallenges request), history ++ [⟨55, .unavailable .unknownChallenges⟩]) := rfl

theorem missing_challenge_retains_error (history) :
    execute .checked { environment with challenges := some [] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩]) := rfl

theorem ambiguous_equal_challenges_retains_error (history) :
    execute .checked { environment with challenges := some [(challengeKey, some challenge), (challengeKey, some challenge)] } response machine request history =
      ((machine, .unavailable .ambiguousChallenge request), history ++ [⟨55, .unavailable .ambiguousChallenge⟩]) := rfl

theorem unknown_challenge_retains_error (history) :
    execute .checked { environment with challenges := some [(challengeKey, none)] } response machine request history =
      ((machine, .unavailable .unknownChallenge request), history ++ [⟨55, .unavailable .unknownChallenge⟩]) := rfl

theorem other_challenge_is_not_substituted_retains_error (history) :
    execute .checked environment response machine { request with challenge := 9 } history =
      ((machine, .unavailable .missingChallenge { request with challenge := 9 }), history ++ [⟨55, .unavailable .missingChallenge⟩]) := rfl

theorem other_challenge_snapshot_is_not_substituted_retains_error (history) :
    execute .checked { environment with challenges := some [((9, 8, 2), some challenge)] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩]) := rfl

theorem other_challenge_incarnation_is_not_substituted_retains_error (history) :
    execute .checked { environment with challenges := some [((10, 8, 1), some challenge)] } response machine request history =
      ((machine, .unavailable .missingChallenge request), history ++ [⟨55, .unavailable .missingChallenge⟩]) := rfl

theorem inverted_interval_is_not_repaired_retains_error (history) :
    execute .checked (challengeEnvironment { challenge with expiresAt := 4 }) response machine request history =
      ((machine, .unavailable .invalidInterval request), history ++ [⟨55, .unavailable .invalidInterval⟩]) := rfl

theorem unknown_response_is_not_absent_retains_error (history) :
    execute .checked environment none machine request history =
      ((machine, .unavailable .unknownResponse request), history ++ [⟨55, .unavailable .unknownResponse⟩]) := rfl

end CWE.ExternalIdentityExamples
