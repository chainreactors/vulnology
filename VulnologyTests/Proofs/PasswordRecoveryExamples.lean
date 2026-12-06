import VulnologyExamples.PasswordRecoveryExamples

namespace VulnologyTests.Proofs.PasswordRecoveryExamples

theorem password_recovery_repeated_can_be_submitted : (
CWE.PasswordRecoveryProtocol.canSubmit
  CWE.PasswordRecoveryExamples.repeated
) :=
CWE.PasswordRecoveryExamples.repeated_can_be_submitted

theorem password_recovery_repeated_history_is_executed : (
CWE.PasswordRecoveryProtocol.executedHistory
  (CWE.PasswordRecoveryProtocol.run CWE.PasswordRecoveryProtocol.unlimitedPolicy) CWE.PasswordRecoveryExamples.repeated
) :=
CWE.PasswordRecoveryExamples.repeated_history_is_executed

theorem password_recovery_guessable_question_is_weak : (
CWE.WeakRecoveryQuestion
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy)
  CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.guessable_question_is_weak

theorem password_recovery_publicly_found_answer_is_weak : (
CWE.WeakRecoveryQuestion
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy)
  CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.publicly_found_answer_is_weak

theorem password_recovery_no_guessing_resources_prevents_question_witness : (
¬CWE.WeakRecoveryQuestion
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy)
    (let __src := CWE.PasswordRecoveryExamples.answerOnly;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
      question :=
        Option.some
          (let __src := CWE.PasswordRecoveryExamples.sampleQuestion;
          { credential := __src.credential, used := __src.used, attackerAuthorized := __src.attackerAuthorized,
            budget := 0, publicSeeds := __src.publicSeeds, known := __src.known, dictionary := __src.dictionary }),
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages, victim := __src.victim, capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.no_guessing_resources_prevents_question_witness

theorem password_recovery_unused_guessable_question_is_not_weak_gate : (
¬CWE.WeakRecoveryQuestion
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.repairedPolicy)
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.unused_guessable_question_is_not_weak_gate

theorem password_recovery_unrelated_question_identity_is_not_bound : (
¬CWE.WeakRecoveryQuestion
    (let __src := CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy;
    { setting := __src.setting, forgotten := __src.forgotten, withoutOriginal := __src.withoutOriginal,
      answers := __src.answers, questionAuthenticates := __src.questionAuthenticates, questionFor := fun x => 8,
      delivered := __src.delivered, recoveryMaterial := __src.recoveryMaterial,
      approvedRecipient := __src.approvedRecipient, original := __src.original, actor := __src.actor,
      attacker := __src.attacker, canInitiate := __src.canInitiate, executedHistory := __src.executedHistory,
      events := __src.events, now := __src.now, limit := __src.limit, short := __src.short,
      causallyDenied := __src.causallyDenied })
    CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.unrelated_question_identity_is_not_bound

theorem password_recovery_strong_second_factor_still_recovers : (
(CWE.PasswordRecoveryExamples.secondFactor
      CWE.PasswordRecoveryExamples.request).change.Changed
) :=
CWE.PasswordRecoveryExamples.strong_second_factor_still_recovers

theorem password_recovery_strong_second_factor_prevents_answer_only_admission : (
¬CWE.WeakRecoveryQuestion
    (CWE.PasswordRecoveryProtocol.modelFor CWE.PasswordRecoveryProtocol.questionPolicy
      CWE.PasswordRecoveryExamples.secondFactor)
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.strong_second_factor_prevents_answer_only_admission

theorem password_recovery_question_recovery_is_weak : (
CWE.WeakPasswordRecovery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy)
  CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.question_recovery_is_weak

theorem password_recovery_wrong_recipient_delivery : (
CWE.RecoveryMisdelivery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.wrongRecipientPolicy)
  CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.wrong_recipient_delivery

theorem password_recovery_wrong_recipient_recovery_is_weak : (
CWE.WeakPasswordRecovery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.wrongRecipientPolicy)
  CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.wrong_recipient_recovery_is_weak

theorem password_recovery_other_account_material_is_not_misdelivery_witness : (
¬CWE.RecoveryMisdelivery
    (let __src := CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.wrongRecipientPolicy;
    {
      setting :=
        let __src := CWE.PasswordRecoveryProtocol.setting CWE.PasswordRecoveryProtocol.wrongRecipientPolicy;
        { authentication := __src.authentication, target := fun x => 8, feasible := __src.feasible,
          changed := __src.changed },
      forgotten := __src.forgotten, withoutOriginal := __src.withoutOriginal, answers := __src.answers,
      questionAuthenticates := __src.questionAuthenticates, questionFor := __src.questionFor,
      delivered := __src.delivered, recoveryMaterial := __src.recoveryMaterial,
      approvedRecipient := __src.approvedRecipient, original := __src.original, actor := __src.actor,
      attacker := __src.attacker, canInitiate := __src.canInitiate, executedHistory := __src.executedHistory,
      events := __src.events, now := __src.now, limit := __src.limit, short := __src.short,
      causallyDenied := __src.causallyDenied })
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.other_account_material_is_not_misdelivery_witness

theorem password_recovery_arbitrary_notice_is_not_recovery_misdelivery : (
¬CWE.RecoveryMisdelivery
    (CWE.PasswordRecoveryProtocol.modelFor CWE.PasswordRecoveryProtocol.wrongRecipientPolicy
      CWE.PasswordRecoveryExamples.notice)
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.arbitrary_notice_is_not_recovery_misdelivery

theorem password_recovery_rapid_resets_cause_denial : (
CWE.RecoveryResetDenial
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
  CWE.PasswordRecoveryExamples.repeated
) :=
CWE.PasswordRecoveryExamples.rapid_resets_cause_denial

theorem password_recovery_unauthenticated_rapid_resets_cause_denial : (
CWE.RecoveryResetDenial
  (CWE.PasswordRecoveryProtocol.model
    (let __src := CWE.PasswordRecoveryProtocol.unlimitedPolicy;
    { authentication := CWE.PasswordRecoveryProtocol.AuthMode.ignoreAlternate, recipient := __src.recipient,
      rate := __src.rate, material := __src.material }))
  (let __src := CWE.PasswordRecoveryExamples.repeated;
  { context := __src.context, evidence := CWE.PasswordChangeExamples.absent, forgotten := __src.forgotten,
    question := __src.question, answer := __src.answer, registered := __src.registered,
    requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := __src.clock,
    now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit, events := __src.events,
    initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
    capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.unauthenticated_rapid_resets_cause_denial

theorem password_recovery_repeated_recovery_is_weak : (
CWE.WeakPasswordRecovery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
  CWE.PasswordRecoveryExamples.repeated
) :=
CWE.PasswordRecoveryExamples.repeated_recovery_is_weak

theorem password_recovery_original_password_sent : (
CWE.RecoveryOriginalPasswordSent
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.originalPolicy) CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.original_password_sent

theorem password_recovery_other_account_original_is_not_sent_witness : (
¬CWE.RecoveryOriginalPasswordSent
    (let __src := CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.originalPolicy;
    { setting := __src.setting, forgotten := __src.forgotten, withoutOriginal := __src.withoutOriginal,
      answers := __src.answers, questionAuthenticates := __src.questionAuthenticates, questionFor := __src.questionFor,
      delivered := __src.delivered, recoveryMaterial := __src.recoveryMaterial,
      approvedRecipient := __src.approvedRecipient, original := fun x => Option.some (8, 100), actor := __src.actor,
      attacker := __src.attacker, canInitiate := __src.canInitiate, executedHistory := __src.executedHistory,
      events := __src.events, now := __src.now, limit := __src.limit, short := __src.short,
      causallyDenied := __src.causallyDenied })
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.other_account_original_is_not_sent_witness

theorem password_recovery_original_password_sent_without_reset : (
(CWE.PasswordRecoveryProtocol.run
          CWE.PasswordRecoveryProtocol.originalPolicy CWE.PasswordRecoveryExamples.request).change.verdict =
    CWE.PasswordOperationProtocol.Verdict.unchanged ∧
  (CWE.PasswordRecoveryProtocol.run CWE.PasswordRecoveryProtocol.originalPolicy
          CWE.PasswordRecoveryExamples.request).change.after =
    (CWE.PasswordRecoveryProtocol.run CWE.PasswordRecoveryProtocol.originalPolicy
          CWE.PasswordRecoveryExamples.request).change.before
) :=
CWE.PasswordRecoveryExamples.original_password_sent_without_reset

theorem password_recovery_original_password_recovery_is_weak : (
CWE.WeakPasswordRecovery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.originalPolicy) CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.original_password_recovery_is_weak

theorem password_recovery_ignored_authentication_recovery_is_weak : (
CWE.WeakPasswordRecovery
  (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.ignoredPolicy)
  CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.ignored_authentication_recovery_is_weak

theorem password_recovery_legitimate_recovery_changes_password : (
(CWE.PasswordRecoveryProtocol.repaired
      CWE.PasswordRecoveryExamples.request).change.Changed
) :=
CWE.PasswordRecoveryExamples.legitimate_recovery_changes_password

theorem password_recovery_temporary_password_sent : (
(CWE.PasswordRecoveryProtocol.repaired
      CWE.PasswordRecoveryExamples.request).delivery =
  Option.some
    { recipient := 10, kind := CWE.PasswordRecoveryProtocol.MaterialMode.temporary, payload := 200, target := 7 }
) :=
CWE.PasswordRecoveryExamples.temporary_password_sent

theorem password_recovery_one_reset_is_not_rate_denial : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.one_reset_is_not_rate_denial

theorem password_recovery_readable_recovery_mail_prevents_rate_denial : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.repeated;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages,
      victim :=
        let __src := CWE.PasswordRecoveryExamples.repeated.victim;
        { identity := __src.identity, passwords := __src.passwords, alternatives := __src.alternatives,
          readableMailboxes := [10] },
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.readable_recovery_mail_prevents_rate_denial

theorem password_recovery_retained_session_prevents_rate_denial : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.repeated;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages,
      victim :=
        let __src := CWE.PasswordRecoveryExamples.repeated.victim;
        { identity := __src.identity, passwords := __src.passwords,
          alternatives := [CWE.PasswordChangeExamples.session], readableMailboxes := __src.readableMailboxes },
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.retained_session_prevents_rate_denial

theorem password_recovery_no_submission_capability_prevents_rate_denial : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.repeated;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages, victim := __src.victim, capabilities := [] })
) :=
CWE.PasswordRecoveryExamples.no_submission_capability_prevents_rate_denial

theorem password_recovery_history_cannot_inject_approved_capabilities : (
∀
  (next : CWE.PasswordRecoveryProtocol.ServerState),
  ¬CWE.PasswordRecoveryProtocol.Step (CWE.PasswordRecoveryProtocol.run CWE.PasswordRecoveryProtocol.unlimitedPolicy)
      (let __src := CWE.PasswordRecoveryExamples.request;
      { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
        answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
        replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
        shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
        messages := __src.messages, victim := __src.victim, capabilities := [] })
      (CWE.PasswordRecoveryProtocol.initial CWE.PasswordRecoveryExamples.request) CWE.PasswordRecoveryExamples.request
      next
) :=
CWE.PasswordRecoveryExamples.history_cannot_inject_approved_capabilities

theorem password_recovery_authorized_reset_is_not_attacker_denial : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.repeated;
    {
      context :=
        let __src := CWE.PasswordRecoveryExamples.repeated.context;
        { identity := __src.identity, actor := __src.actor, issuer := __src.issuer, challenge := __src.challenge,
          current := __src.current, feasible := __src.feasible, authorized := Bool.true },
      evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question, answer := __src.answer,
      registered := __src.registered, requestedRecipient := __src.requestedRecipient, replacement := __src.replacement,
      clock := __src.clock, now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit,
      events := __src.events, initialPassword := __src.initialPassword, messages := __src.messages,
      victim := __src.victim, capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.authorized_reset_is_not_attacker_denial

theorem password_recovery_unrelated_target_events_do_not_count : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.request;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit,
      events :=
        [{ target := 8, actor := 99, moment := 3, committed := Bool.true },
          { target := 8, actor := 99, moment := 4, committed := Bool.true }],
      initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.unrelated_target_events_do_not_count

theorem password_recovery_old_reset_events_do_not_count : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.request;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := 50, limit := __src.limit,
      shortLimit := __src.shortLimit,
      events :=
        [{ target := 7, actor := 99, moment := 3, committed := Bool.true },
          { target := 7, actor := 99, moment := 4, committed := Bool.true }],
      initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.old_reset_events_do_not_count

theorem password_recovery_another_actor_resets_do_not_count : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.request;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit,
      events :=
        [{ target := 7, actor := 88, moment := 3, committed := Bool.true },
          { target := 7, actor := 88, moment := 4, committed := Bool.true }],
      initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.another_actor_resets_do_not_count

theorem password_recovery_failed_requests_are_not_effectful_resets : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.request;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit,
      events :=
        [{ target := 7, actor := 99, moment := 3, committed := Bool.false },
          { target := 7, actor := 99, moment := 4, committed := Bool.false }],
      initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.failed_requests_are_not_effectful_resets

theorem password_recovery_already_invalid_credential_is_not_this_reset_cause : (
¬CWE.RecoveryResetDenial
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy)
    (let __src := CWE.PasswordRecoveryExamples.repeated;
    { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages,
      victim :=
        let __src := CWE.PasswordRecoveryExamples.repeated.victim;
        { identity := __src.identity, passwords := [999], alternatives := __src.alternatives,
          readableMailboxes := __src.readableMailboxes },
      capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.already_invalid_credential_is_not_this_reset_cause

theorem password_recovery_throttled_reset_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        CWE.PasswordRecoveryExamples.repeated).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.rateBlocked
) :=
CWE.PasswordRecoveryExamples.throttled_reset_is_explicit_error

theorem password_recovery_missing_recipient_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := __src.answer, registered := Option.none,
          requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := __src.clock,
          now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit, events := __src.events,
          initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
          capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingRecipient
) :=
CWE.PasswordRecoveryExamples.missing_recipient_is_explicit_error

theorem password_recovery_missing_original_reference_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        {
          context :=
            let __src := CWE.PasswordRecoveryExamples.request.context;
            { identity := __src.identity, actor := __src.actor, issuer := __src.issuer, challenge := __src.challenge,
              current := Option.none, feasible := __src.feasible, authorized := __src.authorized },
          evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question, answer := __src.answer,
          registered := __src.registered, requestedRecipient := __src.requestedRecipient,
          replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
          shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
          messages := __src.messages, victim := __src.victim, capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingCurrent
) :=
CWE.PasswordRecoveryExamples.missing_original_reference_is_explicit_error

theorem password_recovery_unavailable_environment_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        {
          context :=
            let __src := CWE.PasswordRecoveryExamples.request.context;
            { identity := __src.identity, actor := __src.actor, issuer := __src.issuer, challenge := __src.challenge,
              current := __src.current, feasible := Bool.false, authorized := __src.authorized },
          evidence := __src.evidence, forgotten := __src.forgotten, question := __src.question, answer := __src.answer,
          registered := __src.registered, requestedRecipient := __src.requestedRecipient,
          replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
          shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
          messages := __src.messages, victim := __src.victim, capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.unreachable
) :=
CWE.PasswordRecoveryExamples.unavailable_environment_is_explicit_error

theorem password_recovery_missing_limit_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := __src.answer, registered := __src.registered,
          requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := __src.clock,
          now := __src.now, limit := Option.none, shortLimit := __src.shortLimit, events := __src.events,
          initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
          capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingLimit
) :=
CWE.PasswordRecoveryExamples.missing_limit_is_explicit_error

theorem password_recovery_invalid_limit_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := __src.answer, registered := __src.registered,
          requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := __src.clock,
          now := __src.now, limit := Option.some { width := 0, budget := 2 }, shortLimit := __src.shortLimit,
          events := __src.events, initialPassword := __src.initialPassword, messages := __src.messages,
          victim := __src.victim, capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.invalidLimit
) :=
CWE.PasswordRecoveryExamples.invalid_limit_is_explicit_error

theorem password_recovery_clock_regression_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := __src.answer, registered := __src.registered,
          requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := 6,
          now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit, events := __src.events,
          initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
          capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.clockRegression
) :=
CWE.PasswordRecoveryExamples.clock_regression_is_explicit_error

theorem password_recovery_missing_question_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.run
        CWE.PasswordRecoveryProtocol.questionPolicy
        (let __src := CWE.PasswordRecoveryExamples.answerOnly;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten, question := Option.none,
          answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
          replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
          shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
          messages := __src.messages, victim := __src.victim, capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.missingQuestion
) :=
CWE.PasswordRecoveryExamples.missing_question_is_explicit_error

theorem password_recovery_incorrect_answer_is_explicit_rejection : (
(CWE.PasswordRecoveryProtocol.run
        CWE.PasswordRecoveryProtocol.questionPolicy
        (let __src := CWE.PasswordRecoveryExamples.answerOnly;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := Option.some 99, registered := __src.registered,
          requestedRecipient := __src.requestedRecipient, replacement := __src.replacement, clock := __src.clock,
          now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit, events := __src.events,
          initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
          capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.authenticationRejected
) :=
CWE.PasswordRecoveryExamples.incorrect_answer_is_explicit_rejection

theorem password_recovery_no_fresh_password_is_explicit_error : (
(CWE.PasswordRecoveryProtocol.repaired
        (let __src := CWE.PasswordRecoveryExamples.request;
        { context := __src.context, evidence := __src.evidence, forgotten := __src.forgotten,
          question := __src.question, answer := __src.answer, registered := __src.registered,
          requestedRecipient := __src.requestedRecipient, replacement := Option.some 100, clock := __src.clock,
          now := __src.now, limit := __src.limit, shortLimit := __src.shortLimit, events := __src.events,
          initialPassword := __src.initialPassword, messages := __src.messages, victim := __src.victim,
          capabilities := __src.capabilities })).change.verdict =
  CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.notFresh
) :=
CWE.PasswordRecoveryExamples.no_fresh_password_is_explicit_error

theorem password_recovery_routine_password_change_is_not_forgotten_recovery : (
¬CWE.WeakPasswordRecovery
    (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.originalPolicy)
    (let __src := CWE.PasswordRecoveryExamples.request;
    { context := __src.context, evidence := __src.evidence, forgotten := Bool.false, question := __src.question,
      answer := __src.answer, registered := __src.registered, requestedRecipient := __src.requestedRecipient,
      replacement := __src.replacement, clock := __src.clock, now := __src.now, limit := __src.limit,
      shortLimit := __src.shortLimit, events := __src.events, initialPassword := __src.initialPassword,
      messages := __src.messages, victim := __src.victim, capabilities := __src.capabilities })
) :=
CWE.PasswordRecoveryExamples.routine_password_change_is_not_forgotten_recovery

theorem password_recovery_unverified_recovery_also_satisfies_620 : (
CWE.UnverifiedPasswordChange
  (CWE.PasswordRecoveryProtocol.setting CWE.PasswordRecoveryProtocol.ignoredPolicy)
  CWE.PasswordRecoveryExamples.answerOnly
) :=
CWE.PasswordRecoveryExamples.unverified_recovery_also_satisfies_620

theorem password_recovery_original_delivery_without_change_is_not_620 : (
¬CWE.UnverifiedPasswordChange
    (CWE.PasswordRecoveryProtocol.setting CWE.PasswordRecoveryProtocol.originalPolicy)
    CWE.PasswordRecoveryExamples.request
) :=
CWE.PasswordRecoveryExamples.original_delivery_without_change_is_not_620

theorem password_recovery_error_retains_redacted_audit_history : (
∀
  (history : List CWE.PasswordRecoveryProtocol.Audit),
  (CWE.PasswordRecoveryProtocol.execute CWE.PasswordRecoveryProtocol.repaired CWE.PasswordRecoveryExamples.repeated
        history).snd =
    history ++
      [{
          change :=
            { identity := 7, actor := 99, check := Option.some Bool.true, established := Option.some 7,
              verdict :=
                CWE.PasswordOperationProtocol.Verdict.error CWE.PasswordOperationProtocol.Failure.rateBlocked },
          moment := 5, delivery := Option.none }]
) :=
CWE.PasswordRecoveryExamples.error_retains_redacted_audit_history

theorem password_recovery_original_delivery_audit_contains_no_password : (
∀
  (history : List CWE.PasswordRecoveryProtocol.Audit),
  (CWE.PasswordRecoveryProtocol.execute (CWE.PasswordRecoveryProtocol.run CWE.PasswordRecoveryProtocol.originalPolicy)
        CWE.PasswordRecoveryExamples.request history).snd =
    history ++
      [{
          change :=
            { identity := 7, actor := 99, check := Option.some Bool.true, established := Option.some 7,
              verdict := CWE.PasswordOperationProtocol.Verdict.unchanged },
          moment := 5, delivery := Option.some (10, CWE.PasswordRecoveryProtocol.MaterialMode.original) }]
) :=
CWE.PasswordRecoveryExamples.original_delivery_audit_contains_no_password

theorem password_recovery_repaired_excludes_all : (
∀ (request : CWE.PasswordRecoveryProtocol.Request),
  ¬CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.repairedPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

end VulnologyTests.Proofs.PasswordRecoveryExamples
