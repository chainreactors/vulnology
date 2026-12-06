import Vulnology.CWE.PasswordRecoveryProtocol
import VulnologyExamples.PasswordChangeExamples

namespace CWE.PasswordRecoveryExamples

open PasswordOperationProtocol PasswordRecoveryProtocol

abbrev sampleQuestion : CredentialAcquisitionProtocol.Context :=
  ⟨42, true, false, 1, [], [42], [42]⟩

abbrev request : PasswordRecoveryProtocol.Request where
  context := PasswordChangeExamples.sampleContext
  evidence := PasswordChangeExamples.alternateEvidence
  forgotten := true
  question := some sampleQuestion
  answer := some 42
  registered := some 10
  requestedRecipient := some 99
  replacement := some 200
  clock := 0
  now := 5
  limit := some ⟨10, 2⟩
  shortLimit := true
  events := []
  initialPassword := some 100
  messages := []
  victim := ⟨7, [100], [], []⟩
  capabilities := [⟨99, [PasswordChangeExamples.absent, PasswordChangeExamples.alternateEvidence], [42]⟩]

abbrev answerOnly := { request with evidence := PasswordChangeExamples.absent }
abbrev firstReset := { request with now := 3 }
abbrev secondReset := { request with now := 4, replacement := some 300 }
abbrev firstState := advance (run unlimitedPolicy) request (initial request) firstReset
abbrev secondState := advance (run unlimitedPolicy) request firstState secondReset
abbrev repeated := stamp request secondState { request with replacement := some 400 }

theorem repeated_can_be_submitted : canSubmit repeated := by decide

theorem repeated_history_is_executed : executedHistory (run unlimitedPolicy) repeated := by
  have first : Step (run unlimitedPolicy) repeated (initial repeated) firstReset firstState := ⟨rfl, rfl, rfl, by decide, rfl⟩
  have second : Step (run unlimitedPolicy) repeated firstState secondReset secondState := ⟨rfl, rfl, rfl, by decide, rfl⟩
  exact ⟨[firstReset, secondReset], .cons first (.cons second (.nil _))⟩

theorem guessable_question_is_weak : WeakRecoveryQuestion (model questionPolicy) answerOnly := by
  refine ⟨rfl, 42, ⟨rfl, rfl, Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩⟩,
    ⟨trivial, trivial, rfl, rfl, rfl⟩, ?_⟩
  refine ⟨?_, ⟨.guess, 0⟩, ?_, rfl⟩
  · intro impossible
    cases impossible
  · exact ⟨sampleQuestion, rfl, by change (1 : Nat) ≤ 1; decide⟩

theorem publicly_found_answer_is_weak : WeakRecoveryQuestion (model questionPolicy) answerOnly := by
  refine ⟨rfl, 42, ⟨rfl, rfl, Or.inl ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩⟩,
    ⟨trivial, trivial, rfl, rfl, rfl⟩, ?_⟩
  refine ⟨?_, ⟨.reuse, 0⟩, ?_, rfl⟩
  · intro impossible
    cases impossible
  · exact ⟨sampleQuestion, rfl, by change (1 : Nat) ≤ 1; decide⟩

theorem no_guessing_resources_prevents_question_witness :
    ¬ WeakRecoveryQuestion (model questionPolicy)
      { answerOnly with question := some { sampleQuestion with budget := 0 } } := by
  rintro ⟨_, _, _, _, _, plan, ⟨context, same, feasible⟩, _⟩
  have equal : context = { sampleQuestion with budget := 0 } := Option.some.inj same.symm
  subst context
  change plan.index + 1 ≤ 0 at feasible
  omega

theorem unused_guessable_question_is_not_weak_gate : ¬ WeakRecoveryQuestion (model repairedPolicy) request := by
  rintro ⟨_, _, ⟨impossible, _⟩, _⟩
  cases impossible

theorem unrelated_question_identity_is_not_bound :
    ¬ WeakRecoveryQuestion { model questionPolicy with questionFor := fun _ => 8 } answerOnly := by
  rintro ⟨impossible, _⟩
  cases impossible

def secondFactor (request : PasswordRecoveryProtocol.Request) : Result :=
  if alternateValid request.context request.evidence then run questionPolicy request
  else fail request ⟨some false, none⟩ .authenticationRejected

theorem strong_second_factor_still_recovers : (secondFactor request).change.Changed := ⟨rfl, by decide⟩

theorem strong_second_factor_prevents_answer_only_admission :
    ¬ WeakRecoveryQuestion (modelFor questionPolicy secondFactor) request := by
  rintro ⟨_, _, ⟨_, _, _, changed | delivered⟩, _⟩
  · cases changed.1
  · cases delivered

theorem question_recovery_is_weak : WeakPasswordRecovery (model questionPolicy) answerOnly :=
  ⟨⟨⟨trivial, trivial, rfl⟩, rfl, trivial⟩, Or.inr (Or.inl guessable_question_is_weak)⟩

theorem wrong_recipient_delivery : RecoveryMisdelivery (model wrongRecipientPolicy) request := by
  refine ⟨99, 200, ⟨⟨99, .temporary, 200, 7⟩, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, Or.inr ⟨⟨rfl, by decide⟩, rfl⟩⟩, ?_⟩
  rintro ⟨_, impossible⟩
  cases impossible

theorem wrong_recipient_recovery_is_weak : WeakPasswordRecovery (model wrongRecipientPolicy) request :=
  ⟨⟨⟨trivial, trivial, rfl⟩, rfl, trivial⟩, Or.inr (Or.inr (Or.inl wrong_recipient_delivery))⟩

theorem other_account_material_is_not_misdelivery_witness :
    ¬ RecoveryMisdelivery
      { model wrongRecipientPolicy with setting := { setting wrongRecipientPolicy with target := fun _ => 8 } } request := by
  rintro ⟨_, _, _, ⟨impossible, _⟩, _⟩
  cases impossible

def notice (request : PasswordRecoveryProtocol.Request) : Result :=
  finish request ⟨⟨none, none⟩, request.context.current, request.context.current, .unchanged⟩
    (some ⟨99, .temporary, 999, request.context.identity⟩)

theorem arbitrary_notice_is_not_recovery_misdelivery :
    ¬ RecoveryMisdelivery (modelFor wrongRecipientPolicy notice) request := by
  rintro ⟨_, material, ⟨delivery, sent, _, payload, _⟩, usable, _⟩
  have actual : delivery = ⟨99, .temporary, 999, 7⟩ := Option.some.inj sent.symm
  subst delivery
  subst material
  rcases usable with ⟨_, old | changed⟩
  · cases old
  · cases changed.1.1

theorem rapid_resets_cause_denial : RecoveryResetDenial (model unlimitedPolicy) repeated := by
  refine ⟨rfl, repeated_can_be_submitted, repeated_history_is_executed,
    ⟨rfl, by decide⟩, ⟨rfl, rfl⟩, rfl, ⟨10, 2⟩, rfl, by decide, ?_⟩
  change (2 : Nat) < 3
  decide

theorem unauthenticated_rapid_resets_cause_denial :
    RecoveryResetDenial (model { unlimitedPolicy with authentication := .ignoreAlternate })
      { repeated with evidence := PasswordChangeExamples.absent } := by
  refine ⟨rfl, ?_, ?_, ⟨rfl, by decide⟩, ⟨rfl, rfl⟩, rfl, ⟨10, 2⟩, rfl, by decide, ?_⟩
  · change canSubmit { repeated with evidence := PasswordChangeExamples.absent }
    decide
  · have first : Step (run { unlimitedPolicy with authentication := .ignoreAlternate })
        { repeated with evidence := PasswordChangeExamples.absent }
        (initial repeated) { firstReset with evidence := PasswordChangeExamples.absent } firstState :=
      ⟨rfl, rfl, rfl, by decide, rfl⟩
    have second : Step (run { unlimitedPolicy with authentication := .ignoreAlternate })
        { repeated with evidence := PasswordChangeExamples.absent }
        firstState { secondReset with evidence := PasswordChangeExamples.absent } secondState :=
      ⟨rfl, rfl, rfl, by decide, rfl⟩
    exact ⟨_, .cons first (.cons second (.nil _))⟩
  · change (2 : Nat) < 3
    decide

theorem repeated_recovery_is_weak : WeakPasswordRecovery (model unlimitedPolicy) repeated :=
  ⟨⟨⟨trivial, trivial, rfl⟩, rfl, trivial⟩, Or.inr (Or.inr (Or.inr (Or.inl rapid_resets_cause_denial)))⟩

theorem original_password_sent : RecoveryOriginalPasswordSent (model originalPolicy) request :=
  ⟨10, 100, rfl, ⟨⟨10, .original, 100, 7⟩, rfl, rfl, rfl, rfl⟩⟩

theorem other_account_original_is_not_sent_witness :
    ¬ RecoveryOriginalPasswordSent { model originalPolicy with original := fun _ => some (8, 100) } request := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem original_password_sent_without_reset :
    (run originalPolicy request).change.verdict = .unchanged ∧
      (run originalPolicy request).change.after = (run originalPolicy request).change.before := ⟨rfl, rfl⟩

theorem original_password_recovery_is_weak : WeakPasswordRecovery (model originalPolicy) request :=
  ⟨⟨⟨trivial, trivial, rfl⟩, rfl, trivial⟩, Or.inr (Or.inr (Or.inr (Or.inr original_password_sent)))⟩

theorem ignored_authentication_recovery_is_weak : WeakPasswordRecovery (model ignoredPolicy) answerOnly := by
  refine ⟨⟨⟨trivial, trivial, rfl⟩, rfl, trivial⟩, Or.inl ⟨⟨rfl, by decide⟩, ?_⟩⟩
  rintro ⟨_, _, unsupported⟩
  exact (by decide : ¬ alternateValid answerOnly.context answerOnly.evidence) unsupported

theorem legitimate_recovery_changes_password : (repaired request).change.Changed := ⟨rfl, by decide⟩

theorem temporary_password_sent :
    (repaired request).delivery = some ⟨10, .temporary, 200, 7⟩ := rfl

theorem one_reset_is_not_rate_denial : ¬ RecoveryResetDenial (model unlimitedPolicy) request := by
  rintro ⟨_, _, _, _, _, _, limit, bound, _, excessive⟩
  have same : limit = ⟨10, 2⟩ := Option.some.inj bound.symm
  subst limit
  exact (by decide : ¬ (2 : Nat) < 1) excessive

theorem readable_recovery_mail_prevents_rate_denial :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { repeated with victim := { repeated.victim with readableMailboxes := [10] } } := by
  rintro ⟨_, _, _, _, ⟨_, impossible⟩, _⟩
  cases impossible

theorem retained_session_prevents_rate_denial :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { repeated with victim := { repeated.victim with alternatives := [PasswordChangeExamples.session] } } := by
  rintro ⟨_, _, _, _, ⟨_, impossible⟩, _⟩
  cases impossible

theorem no_submission_capability_prevents_rate_denial :
    ¬ RecoveryResetDenial (model unlimitedPolicy) { repeated with capabilities := [] } := by
  rintro ⟨_, impossible, _⟩
  cases impossible

theorem history_cannot_inject_approved_capabilities (next : ServerState) :
    ¬ Step (run unlimitedPolicy) { request with capabilities := [] }
      (initial request) request next := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

theorem authorized_reset_is_not_attacker_denial :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { repeated with context := { repeated.context with authorized := true } } := by
  rintro ⟨impossible, _⟩
  cases impossible

theorem unrelated_target_events_do_not_count :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { request with events := [⟨8, 99, 3, true⟩, ⟨8, 99, 4, true⟩] } := by
  rintro ⟨_, _, _, _, _, _, limit, bound, _, excessive⟩
  have same : limit = ⟨10, 2⟩ := Option.some.inj bound.symm
  subst limit
  exact (by decide : ¬ (2 : Nat) < 1) excessive

theorem old_reset_events_do_not_count :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { request with now := 50, events := [⟨7, 99, 3, true⟩, ⟨7, 99, 4, true⟩] } := by
  rintro ⟨_, _, _, _, _, _, limit, bound, _, excessive⟩
  have same : limit = ⟨10, 2⟩ := Option.some.inj bound.symm
  subst limit
  exact (by decide : ¬ (2 : Nat) < 1) excessive

theorem another_actor_resets_do_not_count :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { request with events := [⟨7, 88, 3, true⟩, ⟨7, 88, 4, true⟩] } := by
  rintro ⟨_, _, _, _, _, _, limit, bound, _, excessive⟩
  have same : limit = ⟨10, 2⟩ := Option.some.inj bound.symm
  subst limit
  exact (by decide : ¬ (2 : Nat) < 1) excessive

theorem failed_requests_are_not_effectful_resets :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { request with events := [⟨7, 99, 3, false⟩, ⟨7, 99, 4, false⟩] } := by
  rintro ⟨_, _, _, _, _, _, limit, bound, _, excessive⟩
  have same : limit = ⟨10, 2⟩ := Option.some.inj bound.symm
  subst limit
  exact (by decide : ¬ (2 : Nat) < 1) excessive

theorem already_invalid_credential_is_not_this_reset_cause :
    ¬ RecoveryResetDenial (model unlimitedPolicy)
      { repeated with victim := { repeated.victim with passwords := [999] } } := by
  rintro ⟨_, _, _, _, ⟨impossible, _⟩, _⟩
  cases impossible

theorem throttled_reset_is_explicit_error :
    (repaired repeated).change.verdict = .error .rateBlocked := rfl

theorem missing_recipient_is_explicit_error :
    (repaired { request with registered := none }).change.verdict = .error .missingRecipient := rfl

theorem missing_original_reference_is_explicit_error :
    (repaired { request with context := { request.context with current := none } }).change.verdict = .error .missingCurrent := rfl

theorem unavailable_environment_is_explicit_error :
    (repaired { request with context := { request.context with feasible := false } }).change.verdict = .error .unreachable := rfl

theorem missing_limit_is_explicit_error :
    (repaired { request with limit := none }).change.verdict = .error .missingLimit := rfl

theorem invalid_limit_is_explicit_error :
    (repaired { request with limit := some ⟨0, 2⟩ }).change.verdict = .error .invalidLimit := rfl

theorem clock_regression_is_explicit_error :
    (repaired { request with clock := 6 }).change.verdict = .error .clockRegression := rfl

theorem missing_question_is_explicit_error :
    (run questionPolicy { answerOnly with question := none }).change.verdict = .error .missingQuestion := rfl

theorem incorrect_answer_is_explicit_rejection :
    (run questionPolicy { answerOnly with answer := some 99 }).change.verdict = .error .authenticationRejected := rfl

theorem no_fresh_password_is_explicit_error :
    (repaired { request with replacement := some 100 }).change.verdict = .error .notFresh := rfl

theorem routine_password_change_is_not_forgotten_recovery :
    ¬ WeakPasswordRecovery (model originalPolicy) { request with forgotten := false } := by
  rintro ⟨⟨_, impossible, _⟩, _⟩
  cases impossible

theorem unverified_recovery_also_satisfies_620 :
    UnverifiedPasswordChange (setting ignoredPolicy) answerOnly := by
  refine ⟨⟨trivial, trivial, rfl⟩, ⟨rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, unsupported⟩
  exact (by decide : ¬ alternateValid answerOnly.context answerOnly.evidence) unsupported

theorem original_delivery_without_change_is_not_620 :
    ¬ UnverifiedPasswordChange (setting originalPolicy) request := by
  rintro ⟨_, ⟨impossible, _⟩, _⟩
  cases impossible

theorem error_retains_redacted_audit_history (history) :
    (execute repaired repeated history).2 = history ++
      [⟨⟨7, 99, some true, some 7, .error .rateBlocked⟩, 5, none⟩] := rfl

theorem original_delivery_audit_contains_no_password (history) :
    (execute (run originalPolicy) request history).2 = history ++
      [⟨⟨7, 99, some true, some 7, .unchanged⟩, 5, some (10, .original)⟩] := rfl

end CWE.PasswordRecoveryExamples
