import VulnologyExamples.SessionExamples

namespace VulnologyTests.Proofs.SessionExamples

theorem session_authenticated : (
∀ (timeouts : CWE.SessionProtocol.Timeouts),
  (CWE.SessionExamples.lifecycle
        (let __src := CWE.SessionExamples.login;
        { session := __src.session, moment := __src.moment, attempt := __src.attempt, timeouts := timeouts,
          bounds := __src.bounds })
        (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
          (let __src := CWE.SessionExamples.login;
          { session := __src.session, moment := __src.moment, attempt := __src.attempt, timeouts := timeouts,
            bounds := __src.bounds }))
        (let __src := CWE.SessionExamples.original;
        { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
          timeouts := timeouts, active := __src.active })).AuthenticatedSession
    Bool.false 21 7
) :=
@CWE.SessionExamples.authenticated

theorem session_legitimate_creation_usable : (
CWE.SessionExamples.started.current =
  Option.some CWE.SessionExamples.original
) :=
@CWE.SessionExamples.legitimate_creation_usable

theorem session_valid_session_access_has_effect : (
(CWE.SessionProtocol.handle CWE.SessionExamples.started
      { session := 21, moment := 1, command := CWE.SessionProtocol.Command.access }).protectedValue =
  CWE.SessionExamples.started.protectedValue + 1
) :=
@CWE.SessionExamples.valid_session_access_has_effect

theorem session_known_missing_inactivity : (
CWE.InsufficientSessionTimeout
  (CWE.SessionExamples.timeoutModel
    (let __src := CWE.SessionExamples.login;
    { session := __src.session, moment := __src.moment, attempt := __src.attempt,
      timeouts := { inactivity := Option.none, absolute := Option.some 20 }, bounds := __src.bounds })
    (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
      (let __src := CWE.SessionExamples.login;
      { session := __src.session, moment := __src.moment, attempt := __src.attempt,
        timeouts := { inactivity := Option.none, absolute := Option.some 20 }, bounds := __src.bounds }))
    (let __src := CWE.SessionExamples.original;
    { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
      timeouts := { inactivity := Option.none, absolute := Option.some 20 }, active := __src.active }))
  Bool.false 21
) :=
@CWE.SessionExamples.known_missing_inactivity

theorem session_known_missing_absolute : (
CWE.InsufficientSessionTimeout
  (CWE.SessionExamples.timeoutModel
    (let __src := CWE.SessionExamples.login;
    { session := __src.session, moment := __src.moment, attempt := __src.attempt,
      timeouts := { inactivity := Option.some 5, absolute := Option.none }, bounds := __src.bounds })
    (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
      (let __src := CWE.SessionExamples.login;
      { session := __src.session, moment := __src.moment, attempt := __src.attempt,
        timeouts := { inactivity := Option.some 5, absolute := Option.none }, bounds := __src.bounds }))
    (let __src := CWE.SessionExamples.original;
    { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
      timeouts := { inactivity := Option.some 5, absolute := Option.none }, active := __src.active }))
  Bool.false 21
) :=
@CWE.SessionExamples.known_missing_absolute

theorem session_excessive_inactivity : (
CWE.InsufficientSessionTimeout
  (CWE.SessionExamples.timeoutModel
    (let __src := CWE.SessionExamples.login;
    { session := __src.session, moment := __src.moment, attempt := __src.attempt,
      timeouts := { inactivity := Option.some 6, absolute := Option.some 20 }, bounds := __src.bounds })
    (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
      (let __src := CWE.SessionExamples.login;
      { session := __src.session, moment := __src.moment, attempt := __src.attempt,
        timeouts := { inactivity := Option.some 6, absolute := Option.some 20 }, bounds := __src.bounds }))
    (let __src := CWE.SessionExamples.original;
    { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
      timeouts := { inactivity := Option.some 6, absolute := Option.some 20 }, active := __src.active }))
  Bool.false 21
) :=
@CWE.SessionExamples.excessive_inactivity

theorem session_excessive_absolute : (
CWE.InsufficientSessionTimeout
  (CWE.SessionExamples.timeoutModel
    (let __src := CWE.SessionExamples.login;
    { session := __src.session, moment := __src.moment, attempt := __src.attempt,
      timeouts := { inactivity := Option.some 5, absolute := Option.some 21 }, bounds := __src.bounds })
    (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
      (let __src := CWE.SessionExamples.login;
      { session := __src.session, moment := __src.moment, attempt := __src.attempt,
        timeouts := { inactivity := Option.some 5, absolute := Option.some 21 }, bounds := __src.bounds }))
    (let __src := CWE.SessionExamples.original;
    { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
      timeouts := { inactivity := Option.some 5, absolute := Option.some 21 }, active := __src.active }))
  Bool.false 21
) :=
@CWE.SessionExamples.excessive_absolute

theorem session_bounded_creation_no_1463 : (
∀ (state : CWE.SessionProtocol.State)
  (creation : CWE.SessionProtocol.Login) (session : CWE.SessionProtocol.Session),
  ¬CWE.InsufficientSessionTimeout
      (CWE.SessionExamples.timeoutModel creation (CWE.SessionProtocol.establish state creation) session) Bool.false
      session.id
) :=
@CWE.SessionExamples.bounded_creation_no_1463

theorem session_correct_timeout_configuration_no_1463 : (
¬CWE.InsufficientSessionTimeout
    (CWE.SessionExamples.timeoutModel CWE.SessionExamples.login CWE.SessionExamples.started
      CWE.SessionExamples.original)
    Bool.false 21
) :=
@CWE.SessionExamples.correct_timeout_configuration_no_1463

theorem session_checked_creation_rejects_missing_timeout : (
(CWE.SessionProtocol.establish
        CWE.SessionProtocol.initial
        (let __src := CWE.SessionExamples.login;
        { session := __src.session, moment := __src.moment, attempt := __src.attempt,
          timeouts := { inactivity := Option.none, absolute := Option.some 20 },
          bounds := __src.bounds })).audit.head? =
  Option.some
    { session := 21, moment := 0,
      verdict := CWE.SessionProtocol.Verdict.error CWE.SessionProtocol.Failure.timeoutPolicy }
) :=
@CWE.SessionExamples.checked_creation_rejects_missing_timeout

theorem session_ignored_idle_expiration : (
CWE.ImproperSessionInvalidation
  (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started
    CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.idle
    CWE.SessionProtocol.ignoreTimeout)
  Bool.false Bool.true 21
) :=
@CWE.SessionExamples.ignored_idle_expiration

theorem session_expired_session_has_real_effect : (
(CWE.SessionProtocol.ignoreTimeout CWE.SessionExamples.started
      CWE.SessionExamples.idle).protectedValue =
  1
) :=
@CWE.SessionExamples.expired_session_has_real_effect

theorem session_ignored_absolute_expiration : (
CWE.ImproperSessionInvalidation
  (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started
    CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.absolute
    CWE.SessionProtocol.ignoreTimeout)
  Bool.false Bool.true 21
) :=
@CWE.SessionExamples.ignored_absolute_expiration

theorem session_client_logout_is_not_termination : (
CWE.ImproperSessionInvalidation
  (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started
    CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout
    CWE.SessionProtocol.clientOnlyLogout)
  Bool.false Bool.true 21
) :=
@CWE.SessionExamples.client_logout_is_not_termination

theorem session_client_logout_allows_later_access : (
(CWE.SessionProtocol.clientOnlyLogout
      (CWE.SessionProtocol.clientOnlyLogout CWE.SessionExamples.started CWE.SessionExamples.logout)
      { session := 21, moment := 2, command := CWE.SessionProtocol.Command.access }).protectedValue =
  1
) :=
@CWE.SessionExamples.client_logout_allows_later_access

theorem session_inactive_flag_is_not_effective_termination : (
CWE.ImproperSessionInvalidation
  (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started
    CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout
    CWE.SessionProtocol.ignoreActive)
  Bool.false Bool.true 21
) :=
@CWE.SessionExamples.inactive_flag_is_not_effective_termination

theorem session_inactive_flag_still_has_real_effect : (
(CWE.SessionProtocol.ignoreActive CWE.SessionExamples.started
        CWE.SessionExamples.logout).current =
    Option.some
      (let __src := CWE.SessionExamples.original;
      { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
        timeouts := __src.timeouts, active := Bool.false }) ∧
  (CWE.SessionProtocol.ignoreActive
        (CWE.SessionProtocol.ignoreActive CWE.SessionExamples.started CWE.SessionExamples.logout)
        { session := 21, moment := 2, command := CWE.SessionProtocol.Command.access }).protectedValue =
    1
) :=
@CWE.SessionExamples.inactive_flag_still_has_real_effect

theorem session_checked_runtime_no_1464 : (
∀ (creation : CWE.SessionProtocol.Login)
  (created : CWE.SessionProtocol.State) (session : CWE.SessionProtocol.Session) (before : CWE.SessionProtocol.State)
  (prior : CWE.SessionProtocol.Session) (action : CWE.SessionProtocol.Action),
  ¬CWE.ImproperSessionInvalidation
      (CWE.SessionExamples.invalidationModel creation created session before prior action CWE.SessionProtocol.handle)
      Bool.false Bool.true session.id
) :=
@CWE.SessionExamples.checked_runtime_no_1464

theorem session_inactive_flag_cannot_authorize_effect : (
CWE.SessionProtocol.NoReadmission CWE.SessionProtocol.handle
  (let __src := CWE.SessionExamples.started;
  { clock := __src.clock,
    current :=
      Option.some
        (let __src := CWE.SessionExamples.original;
        { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
          timeouts := __src.timeouts, active := Bool.false }),
    authentication := __src.authentication, protectedValue := __src.protectedValue, audit := __src.audit })
  21
) :=
@CWE.SessionExamples.inactive_flag_cannot_authorize_effect

theorem session_expired_access_rejected : (
(CWE.SessionProtocol.handle CWE.SessionExamples.started
      CWE.SessionExamples.idle).protectedValue =
  0
) :=
@CWE.SessionExamples.expired_access_rejected

theorem session_logout_access_rejected : (
(CWE.SessionProtocol.handle
      (CWE.SessionProtocol.handle CWE.SessionExamples.started CWE.SessionExamples.logout)
      { session := 21, moment := 2, command := CWE.SessionProtocol.Command.access }).protectedValue =
  0
) :=
@CWE.SessionExamples.logout_access_rejected

theorem session_revocation_access_rejected : (
(CWE.SessionProtocol.handle
      (CWE.SessionProtocol.handle CWE.SessionExamples.started
        { session := 21, moment := 1, command := CWE.SessionProtocol.Command.revoke })
      { session := 21, moment := 2, command := CWE.SessionProtocol.Command.access }).protectedValue =
  0
) :=
@CWE.SessionExamples.revocation_access_rejected

theorem session_idle_activity_refreshes_only_inactivity : (
(CWE.SessionProtocol.handle
      (CWE.SessionProtocol.handle CWE.SessionExamples.started
        { session := 21, moment := 3, command := CWE.SessionProtocol.Command.access })
      { session := 21, moment := 7, command := CWE.SessionProtocol.Command.access }).protectedValue =
  2
) :=
@CWE.SessionExamples.idle_activity_refreshes_only_inactivity

theorem session_activity_does_not_extend_absolute : (
(CWE.SessionProtocol.handle
      (CWE.SessionProtocol.handle
        (CWE.SessionProtocol.handle
          (CWE.SessionProtocol.handle
            (CWE.SessionProtocol.handle CWE.SessionExamples.started
              { session := 21, moment := 4, command := CWE.SessionProtocol.Command.access })
            { session := 21, moment := 8, command := CWE.SessionProtocol.Command.access })
          { session := 21, moment := 12, command := CWE.SessionProtocol.Command.access })
        { session := 21, moment := 16, command := CWE.SessionProtocol.Command.access })
      { session := 21, moment := 20, command := CWE.SessionProtocol.Command.access }).protectedValue =
  4
) :=
@CWE.SessionExamples.activity_does_not_extend_absolute

theorem session_just_before_idle_deadline_usable : (
(CWE.SessionProtocol.handle CWE.SessionExamples.started
      { session := 21, moment := 4, command := CWE.SessionProtocol.Command.access }).protectedValue =
  1
) :=
@CWE.SessionExamples.just_before_idle_deadline_usable

theorem session_unrelated_session_cannot_use_or_terminate : (
(CWE.SessionProtocol.handle CWE.SessionExamples.started
        { session := 22, moment := 1, command := CWE.SessionProtocol.Command.access }).protectedValue =
    0 ∧
  (CWE.SessionProtocol.handle CWE.SessionExamples.started
        { session := 22, moment := 1, command := CWE.SessionProtocol.Command.logout }).current =
    Option.some CWE.SessionExamples.original
) :=
@CWE.SessionExamples.unrelated_session_cannot_use_or_terminate

theorem session_wrong_session_is_not_this_invalidation : (
¬CWE.ImproperSessionInvalidation
    (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started
      CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original
      { session := 22, moment := 1, command := CWE.SessionProtocol.Command.logout }
      CWE.SessionProtocol.clientOnlyLogout)
    Bool.false Bool.true 21
) :=
@CWE.SessionExamples.wrong_session_is_not_this_invalidation

theorem session_failed_authentication_does_not_create_timeout_defect : (
∀ (session : CWE.SessionProtocol.Session),
  ¬CWE.InsufficientSessionTimeout
      (CWE.SessionExamples.timeoutModel
        (let __src := CWE.SessionExamples.login;
        { session := __src.session, moment := __src.moment, attempt := CWE.AuthenticationExecutionExamples.missing,
          timeouts := __src.timeouts, bounds := __src.bounds })
        (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
          (let __src := CWE.SessionExamples.login;
          { session := __src.session, moment := __src.moment, attempt := CWE.AuthenticationExecutionExamples.missing,
            timeouts := __src.timeouts, bounds := __src.bounds }))
        session)
      Bool.false session.id
) :=
@CWE.SessionExamples.failed_authentication_does_not_create_timeout_defect

theorem session_zero_timeout_is_immediate_not_missing : (
(CWE.SessionProtocol.handle
      (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
        (let __src := CWE.SessionExamples.login;
        { session := __src.session, moment := __src.moment, attempt := __src.attempt,
          timeouts := { inactivity := Option.some 0, absolute := Option.some 20 }, bounds := __src.bounds }))
      { session := 21, moment := 0, command := CWE.SessionProtocol.Command.access }).protectedValue =
  0
) :=
@CWE.SessionExamples.zero_timeout_is_immediate_not_missing

theorem session_checked_management_no_1462 : (
∀ (creation : CWE.SessionProtocol.Login)
  (created : CWE.SessionProtocol.State) (session : CWE.SessionProtocol.Session),
  ¬CWE.ImproperSessionManagement
      (CWE.SessionExamples.managementModel creation created session CWE.SessionProtocol.establish
        CWE.SessionProtocol.handle)
      Bool.false
) :=
@CWE.SessionExamples.checked_management_no_1462

theorem session_bad_creation_is_management_defect : (
CWE.ImproperSessionManagement
  (CWE.SessionExamples.managementModel
    (let __src := CWE.SessionExamples.login;
    { session := __src.session, moment := __src.moment, attempt := __src.attempt,
      timeouts := { inactivity := Option.none, absolute := Option.some 20 }, bounds := __src.bounds })
    (CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.initial
      (let __src := CWE.SessionExamples.login;
      { session := __src.session, moment := __src.moment, attempt := __src.attempt,
        timeouts := { inactivity := Option.none, absolute := Option.some 20 }, bounds := __src.bounds }))
    (let __src := CWE.SessionExamples.original;
    { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := __src.lastActivity,
      timeouts := { inactivity := Option.none, absolute := Option.some 20 }, active := __src.active })
    CWE.SessionProtocol.uncheckedEstablish CWE.SessionProtocol.handle)
  Bool.false
) :=
@CWE.SessionExamples.bad_creation_is_management_defect

theorem session_bad_runtime_is_management_defect : (
CWE.ImproperSessionManagement
  (CWE.SessionExamples.managementModel CWE.SessionExamples.login CWE.SessionExamples.started
    CWE.SessionExamples.original CWE.SessionProtocol.establish CWE.SessionProtocol.ignoreTimeout)
  Bool.false
) :=
@CWE.SessionExamples.bad_runtime_is_management_defect

theorem session_clock_error_retained : (
(CWE.SessionProtocol.handle
        (CWE.SessionProtocol.handle CWE.SessionExamples.started
          { session := 21, moment := 2, command := CWE.SessionProtocol.Command.tick })
        { session := 21, moment := 1, command := CWE.SessionProtocol.Command.access }).audit.head? =
  Option.some
    { session := 21, moment := 1,
      verdict := CWE.SessionProtocol.Verdict.error CWE.SessionProtocol.Failure.clockRegression }
) :=
@CWE.SessionExamples.clock_error_retained

theorem session_missing_session_error_retained : (
(CWE.SessionProtocol.handle CWE.SessionProtocol.initial
        { session := 21, moment := 1, command := CWE.SessionProtocol.Command.access }).audit.head? =
  Option.some
    { session := 21, moment := 1,
      verdict := CWE.SessionProtocol.Verdict.error CWE.SessionProtocol.Failure.unknownSession }
) :=
@CWE.SessionExamples.missing_session_error_retained

theorem session_inconsistent_snapshot_error_retained : (
(CWE.SessionProtocol.handle
        (let __src := CWE.SessionExamples.started;
        { clock := __src.clock,
          current :=
            Option.some
              (let __src := CWE.SessionExamples.original;
              { id := __src.id, identity := __src.identity, created := __src.created, lastActivity := 2,
                timeouts := __src.timeouts, active := __src.active }),
          authentication := __src.authentication, protectedValue := __src.protectedValue, audit := __src.audit })
        { session := 21, moment := 3, command := CWE.SessionProtocol.Command.access }).audit.head? =
  Option.some
    { session := 21, moment := 3,
      verdict := CWE.SessionProtocol.Verdict.error CWE.SessionProtocol.Failure.invalidSnapshot }
) :=
@CWE.SessionExamples.inconsistent_snapshot_error_retained

theorem session_unknown_observation_is_error : (
CWE.SessionProtocol.interpretObserved 21 Option.none =
  Except.error CWE.SessionProtocol.ObservationFailure.unknownState
) :=
@CWE.SessionExamples.unknown_observation_is_error

theorem session_known_observation : (
CWE.SessionProtocol.interpretObserved 21
    (Option.some (CWE.SessionProtocol.snapshot CWE.SessionExamples.started)) =
  Except.ok CWE.SessionExamples.started
) :=
@CWE.SessionExamples.known_observation

theorem session_unknown_configuration_is_error : (
CWE.SessionProtocol.interpretObserved 21
    (Option.some
      (let __src := CWE.SessionProtocol.snapshot CWE.SessionExamples.started;
      { clock := __src.clock,
        current :=
          Option.some
            { id := 21, identity := 7, created := 0, lastActivity := 0, timeouts := Option.none,
              active := Option.some Bool.true },
        authentication := __src.authentication, protectedValue := __src.protectedValue, audit := __src.audit })) =
  Except.error CWE.SessionProtocol.ObservationFailure.unknownConfiguration
) :=
@CWE.SessionExamples.unknown_configuration_is_error

theorem session_unknown_activity_is_error : (
CWE.SessionProtocol.interpretObserved 21
    (Option.some
      (let __src := CWE.SessionProtocol.snapshot CWE.SessionExamples.started;
      { clock := __src.clock,
        current :=
          Option.some
            { id := 21, identity := 7, created := 0, lastActivity := 0,
              timeouts := Option.some CWE.SessionExamples.settings, active := Option.none },
        authentication := __src.authentication, protectedValue := __src.protectedValue, audit := __src.audit })) =
  Except.error CWE.SessionProtocol.ObservationFailure.unknownActivity
) :=
@CWE.SessionExamples.unknown_activity_is_error

theorem session_wrong_session_observation_is_error : (
CWE.SessionProtocol.interpretObserved 22
    (Option.some (CWE.SessionProtocol.snapshot CWE.SessionExamples.started)) =
  Except.error CWE.SessionProtocol.ObservationFailure.wrongSession
) :=
@CWE.SessionExamples.wrong_session_observation_is_error

theorem session_observation_error_retained : (
∀ (history : List (Nat × CWE.SessionProtocol.ObservationFailure)),
  (CWE.SessionProtocol.observe 21 Option.none history).snd =
    history ++ [(21, CWE.SessionProtocol.ObservationFailure.unknownState)]
) :=
@CWE.SessionExamples.observation_error_retained

theorem case_1463_valid_timeouts_with_a_later_lifecycle_violation : (
open CWE CWE.SessionProtocol CWE.SessionExamples in
  ¬ InsufficientSessionTimeout (timeoutModel login started original) false 21 ∧
    ImproperSessionManagement (managementModel login started original establish ignoreTimeout) false
) :=
open CWE.SessionExamples in ⟨correct_timeout_configuration_no_1463, bad_runtime_is_management_defect⟩

theorem case_1464_correct_termination_after_invalid_creation : (
open CWE CWE.SessionProtocol CWE.SessionExamples in
  let request := { login with timeouts := ⟨none, some 20⟩ }
  let created := uncheckedEstablish initial request
  let session := { original with timeouts := request.timeouts }
  ImproperSessionManagement (managementModel request created session uncheckedEstablish handle) false ∧
    ¬ ImproperSessionInvalidation (invalidationModel request created session created session logout handle) false true 21
) :=
open CWE.SessionExamples in ⟨bad_creation_is_management_defect, checked_runtime_no_1464 _ _ _ _ _ _⟩

end VulnologyTests.Proofs.SessionExamples
