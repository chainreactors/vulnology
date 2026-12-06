import VulnologyExamples.ClientTrustExamples

namespace VulnologyTests.Proofs.ClientTrustExamples

theorem client_trust_actual_effect : (
∀ {variant : CWE.ClientTrustProtocol.Variant}
  {env : CWE.ClientTrustProtocol.Environment} {request : CWE.ClientTrustProtocol.Request}
  {state : CWE.ClientTrustProtocol.State} {checks : CWE.ClientTrustProtocol.Checks},
  CWE.ClientTrustProtocol.evaluate variant env request = CWE.ClientTrustProtocol.Evaluation.allow checks →
    CWE.ClientTrustInterpretation.effect (CWE.ClientTrustProtocol.execute variant) env request state
      (CWE.ClientTrustInterpretation.actual request)
) :=
@CWE.ClientTrustExamples.actual_effect

theorem client_trust_changed_input_witness : (
∀ (operation : CWE.ClientTrustProtocol.Operation)
  (env : CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  CWE.ClientTrustProtocol.Matches request.purpose request.original →
    CWE.ClientTrustProtocol.Matches request.purpose request.actual →
      (request.context.attempt.actor, request.original, request.actual) ∈ env.changes →
        request.context.attempt.actor ∈ env.untrusted →
          request.context.attempt.feasible = Bool.true →
            (∃ replacement,
                request.edit = CWE.ClientTrustProtocol.Edit.replace replacement ∧ replacement ≠ request.original) →
              (CWE.ClientTrustInterpretation.run operation env request state fun x => request.original).fst.decision =
                  Option.some Bool.false →
                ¬CWE.ClientTrustProtocol.Allowed env request →
                  CWE.ClientTrustInterpretation.effect operation env request state
                      (CWE.ClientTrustInterpretation.actual request) →
                    (CWE.ClientTrustInterpretation.security operation env request state).Applies () ∧
                      (CWE.ClientTrustInterpretation.security operation env request state).CausedBypass () () fun x =>
                        request.original
) :=
@CWE.ClientTrustExamples.changed_input_witness

theorem client_trust_authentication_change : (
(CWE.ClientTrustInterpretation.security
        (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication)
        CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack
        CWE.ClientTrustProtocol.initial).Applies
    () ∧
  (CWE.ClientTrustInterpretation.security
        (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication)
        CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack
        CWE.ClientTrustProtocol.initial).CausedBypass
    () () fun x => CWE.ClientTrustExamples.authenticationAttack.original
) :=
@CWE.ClientTrustExamples.authentication_change

theorem client_trust_authentication_bypass : (
CWE.UseOfClientSideAuthentication
  (CWE.ClientTrustInterpretation.clientAuthentication
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.authentication_bypass

theorem client_trust_authorization_change : (
(CWE.ClientTrustInterpretation.security
        (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
        CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack
        CWE.ClientTrustProtocol.initial).Applies
    () ∧
  (CWE.ClientTrustInterpretation.security
        (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
        CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack
        CWE.ClientTrustProtocol.initial).CausedBypass
    () () fun x => CWE.ClientTrustExamples.authorizationAttack.original
) :=
@CWE.ClientTrustExamples.authorization_change

theorem client_trust_authorization_client_enforcement : (
CWE.ClientSideEnforcementOfServerSideSecurity
  (CWE.ClientTrustInterpretation.client
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.authorization_client_enforcement

theorem client_trust_parameter_input_bypass : (
CWE.RelianceOnUntrustedInputs
  (CWE.ClientTrustInterpretation.security
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.parameterClaim) CWE.ClientTrustExamples.environment
    CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.parameter_input_bypass

theorem client_trust_forged_cookie_bypass : (
CWE.RelianceOnCookiesWithoutValidation
  (CWE.ClientTrustInterpretation.cookie (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.cookieClaim)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.cookieAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.forged_cookie_bypass

theorem client_trust_cookie_existence_bypass : (
CWE.RelianceOnCookiesWithoutValidation
  (CWE.ClientTrustInterpretation.cookie
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.cookieExistence)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.existenceAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.cookie_existence_bypass

theorem client_trust_cookie_wrong_user_bypass : (
CWE.RelianceOnCookiesWithoutValidation
  (CWE.ClientTrustInterpretation.cookie
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.cookieWrongUser)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.wrongUserAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.cookie_wrong_user_bypass

theorem client_trust_cookie_wrong_target_bypass : (
CWE.RelianceOnCookiesWithoutValidation
  (CWE.ClientTrustInterpretation.cookie
    (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.cookieWrongTarget)
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.wrongTargetAttack CWE.ClientTrustProtocol.initial)
  ()
) :=
@CWE.ClientTrustExamples.cookie_wrong_target_bypass

theorem client_trust_checked_all_weaknesses_excluded : (
∀ (env : CWE.ClientTrustProtocol.Environment)
  (request : CWE.ClientTrustProtocol.Request) (state : CWE.ClientTrustProtocol.State),
  ¬CWE.ClientSideEnforcementOfServerSideSecurity
        (CWE.ClientTrustInterpretation.client CWE.ClientTrustProtocol.repaired env request state) () ∧
    ¬CWE.UseOfClientSideAuthentication
          (CWE.ClientTrustInterpretation.clientAuthentication CWE.ClientTrustProtocol.repaired env request state) () ∧
      ¬CWE.RelianceOnUntrustedInputs
            (CWE.ClientTrustInterpretation.security CWE.ClientTrustProtocol.repaired env request state) () ∧
        ¬CWE.RelianceOnCookiesWithoutValidation
            (CWE.ClientTrustInterpretation.cookie CWE.ClientTrustProtocol.repaired env request state) ()
) :=
@CWE.ClientTrustExamples.checked_all_weaknesses_excluded

theorem client_trust_checked_legal_available : (
∀ (env : CWE.ClientTrustProtocol.Environment)
  (request : CWE.ClientTrustProtocol.Request) (state : CWE.ClientTrustProtocol.State),
  CWE.ClientTrustProtocol.Matches request.purpose request.actual →
    CWE.ClientTrustProtocol.Allowed env request →
      request.context.attempt.feasible = Bool.true →
        CWE.ClientTrustProtocol.CanPresent request.context.attempt request.context.attempt.request.credential →
          ∃ checks event,
            (CWE.ClientTrustProtocol.repaired (Option.some env) request state).fst =
                CWE.ClientTrustProtocol.Result.executed checks event ∧
              (CWE.ClientTrustProtocol.repaired (Option.some env) request state).snd.protectedValue =
                state.protectedValue + 1
) :=
@CWE.ClientTrustExamples.checked_legal_available

theorem client_trust_all_outcomes_audited : (
∀ (variant : CWE.ClientTrustProtocol.Variant)
  (available : Option CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  (CWE.ClientTrustProtocol.execute variant available request state).snd.audit =
    state.audit ++
      [{ occurrence := request.context.occurrence,
          result := (CWE.ClientTrustProtocol.execute variant available request state).fst.audit }]
) :=
@CWE.ClientTrustExamples.all_outcomes_audited

theorem client_trust_authentication_server_check_really_absent : (
(CWE.ClientTrustProtocol.execute
          CWE.ClientTrustProtocol.Variant.clientAuthentication (Option.some CWE.ClientTrustExamples.environment)
          CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial).fst.checks =
    Option.some CWE.ClientTrustExamples.authenticationChecks ∧
  (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication
          (Option.some CWE.ClientTrustExamples.environment) CWE.ClientTrustExamples.authenticationAttack
          CWE.ClientTrustProtocol.initial).snd.protectedValue =
    1
) :=
@CWE.ClientTrustExamples.authentication_server_check_really_absent

theorem client_trust_authorization_602_without_603_or_784 : (
CWE.ClientSideEnforcementOfServerSideSecurity
    (CWE.ClientTrustInterpretation.client
      (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
      CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack CWE.ClientTrustProtocol.initial)
    () ∧
  ¬CWE.UseOfClientSideAuthentication
        (CWE.ClientTrustInterpretation.clientAuthentication
          (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
          CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack
          CWE.ClientTrustProtocol.initial)
        () ∧
    ¬CWE.RelianceOnCookiesWithoutValidation
        (CWE.ClientTrustInterpretation.cookie
          (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthorization)
          CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack
          CWE.ClientTrustProtocol.initial)
        ()
) :=
@CWE.ClientTrustExamples.authorization_602_without_603_or_784

theorem client_trust_parameter_807_without_client_or_cookie : (
CWE.RelianceOnUntrustedInputs
    (CWE.ClientTrustInterpretation.security
      (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.parameterClaim)
      CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial)
    () ∧
  ¬CWE.ClientSideEnforcementOfServerSideSecurity
        (CWE.ClientTrustInterpretation.client
          (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.parameterClaim)
          CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial)
        () ∧
    ¬CWE.RelianceOnCookiesWithoutValidation
        (CWE.ClientTrustInterpretation.cookie
          (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.parameterClaim)
          CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial)
        ()
) :=
@CWE.ClientTrustExamples.parameter_807_without_client_or_cookie

theorem client_trust_no_approved_change_not_807 : (
∀ (operation : CWE.ClientTrustProtocol.Operation)
  (env : CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  env.changes = [] →
    ¬CWE.RelianceOnUntrustedInputs (CWE.ClientTrustInterpretation.security operation env request state) ()
) :=
@CWE.ClientTrustExamples.no_approved_change_not_807

theorem client_trust_no_actual_edit_not_807 : (
∀ (operation : CWE.ClientTrustProtocol.Operation)
  (env : CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  request.edit = CWE.ClientTrustProtocol.Edit.keep →
    ¬CWE.RelianceOnUntrustedInputs (CWE.ClientTrustInterpretation.security operation env request state) ()
) :=
@CWE.ClientTrustExamples.no_actual_edit_not_807

theorem client_trust_normal_client_really_blocks : (
(CWE.ClientTrustProtocol.execute
          CWE.ClientTrustProtocol.Variant.clientAuthentication (Option.some CWE.ClientTrustExamples.environment)
          (let __src := CWE.ClientTrustExamples.authenticationAttack;
          { context := __src.context, purpose := __src.purpose, original := __src.original,
            edit := CWE.ClientTrustProtocol.Edit.keep })
          CWE.ClientTrustProtocol.initial).fst.audit =
    CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.clientRejected ∧
  (CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication
          (Option.some CWE.ClientTrustExamples.environment)
          (let __src := CWE.ClientTrustExamples.authenticationAttack;
          { context := __src.context, purpose := __src.purpose, original := __src.original,
            edit := CWE.ClientTrustProtocol.Edit.keep })
          CWE.ClientTrustProtocol.initial).snd.protectedValue =
    0
) :=
@CWE.ClientTrustExamples.normal_client_really_blocks

theorem client_trust_checked_rejects_modified_client : (
(CWE.ClientTrustProtocol.repaired
          (Option.some CWE.ClientTrustExamples.environment) CWE.ClientTrustExamples.authenticationAttack
          CWE.ClientTrustProtocol.initial).fst.audit =
    CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.authenticationRejected ∧
  (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
          CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial).snd.protectedValue =
    0
) :=
@CWE.ClientTrustExamples.checked_rejects_modified_client

theorem client_trust_checked_rejects_parameter_and_cookie : (
(CWE.ClientTrustProtocol.repaired
          (Option.some CWE.ClientTrustExamples.environment) CWE.ClientTrustExamples.parameterAttack
          CWE.ClientTrustProtocol.initial).fst.audit =
    CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.securityRejected ∧
  (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
            CWE.ClientTrustExamples.cookieAttack CWE.ClientTrustProtocol.initial).fst.audit =
      CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.securityRejected ∧
    (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
              CWE.ClientTrustExamples.wrongUserAttack CWE.ClientTrustProtocol.initial).fst.audit =
        CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.securityRejected ∧
      (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
              CWE.ClientTrustExamples.wrongTargetAttack CWE.ClientTrustProtocol.initial).fst.audit =
        CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.securityRejected
) :=
@CWE.ClientTrustExamples.checked_rejects_parameter_and_cookie

theorem client_trust_legitimate_use_preserved : (
(CWE.ClientTrustProtocol.repaired
          (Option.some CWE.ClientTrustExamples.authorizedEnvironment) CWE.ClientTrustExamples.legalParameter
          CWE.ClientTrustProtocol.initial).snd.protectedValue =
    1 ∧
  (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
            CWE.ClientTrustExamples.legalCookie CWE.ClientTrustProtocol.initial).snd.protectedValue =
      1 ∧
    (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
            CWE.ClientTrustExamples.legalClient CWE.ClientTrustProtocol.initial).snd.protectedValue =
      1
) :=
@CWE.ClientTrustExamples.legitimate_use_preserved

theorem client_trust_known_empty_registry_rejected : (
(CWE.ClientTrustProtocol.repaired
        (Option.some
          (let __src := CWE.ClientTrustExamples.environment;
          { grants := __src.grants, cookies := [], changes := __src.changes, untrusted := __src.untrusted }))
        CWE.ClientTrustExamples.legalCookie CWE.ClientTrustProtocol.initial).fst.audit =
  CWE.ClientTrustProtocol.AuditResult.denied CWE.ClientTrustProtocol.Failure.securityRejected
) :=
@CWE.ClientTrustExamples.known_empty_registry_rejected

theorem client_trust_missing_environment_audited : (
∀ (state : CWE.ClientTrustProtocol.State),
  (CWE.ClientTrustProtocol.repaired Option.none CWE.ClientTrustExamples.legalClient state).fst.audit =
      CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.unknownEnvironment ∧
    (CWE.ClientTrustProtocol.repaired Option.none CWE.ClientTrustExamples.legalClient state).snd.audit =
      state.audit ++
        [{ occurrence := 30,
            result := CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.unknownEnvironment }]
) :=
@CWE.ClientTrustExamples.missing_environment_audited

theorem client_trust_malformed_context_audited : (
(CWE.ClientTrustProtocol.repaired
          (Option.some CWE.ClientTrustExamples.environment)
          (let __src := CWE.ClientTrustExamples.legalClient;
          { context := __src.context, purpose := CWE.ClientTrustProtocol.Purpose.cookie, original := __src.original,
            edit := __src.edit })
          CWE.ClientTrustProtocol.initial).fst.audit =
    CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.unexpectedInput ∧
  (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
            (let __src := CWE.ClientTrustExamples.legalClient;
            {
              context :=
                let __src := CWE.ClientTrustExamples.context;
                { occurrence := __src.occurrence, user := 8, target := __src.target, attempt := __src.attempt },
              purpose := __src.purpose, original := __src.original, edit := __src.edit })
            CWE.ClientTrustProtocol.initial).fst.audit =
      CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.identityMismatch ∧
    (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
              (let __src := CWE.ClientTrustExamples.legalClient;
              {
                context :=
                  let __src := CWE.ClientTrustExamples.context;
                  { occurrence := __src.occurrence, user := __src.user, target := __src.target,
                    attempt :=
                      let __src := CWE.ClientTrustExamples.validAttempt;
                      { request := __src.request, actor := __src.actor, held := __src.held, feasible := Bool.false } },
                purpose := __src.purpose, original := __src.original, edit := __src.edit })
              CWE.ClientTrustProtocol.initial).fst.audit =
        CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.unreachable ∧
      (CWE.ClientTrustProtocol.repaired (Option.some CWE.ClientTrustExamples.environment)
              (let __src := CWE.ClientTrustExamples.legalClient;
              {
                context :=
                  let __src := CWE.ClientTrustExamples.context;
                  { occurrence := __src.occurrence, user := __src.user, target := __src.target,
                    attempt :=
                      let __src := CWE.ClientTrustExamples.validAttempt;
                      { request := __src.request, actor := __src.actor, held := [], feasible := __src.feasible } },
                purpose := __src.purpose, original := __src.original, edit := __src.edit })
              CWE.ClientTrustProtocol.initial).fst.audit =
        CWE.ClientTrustProtocol.AuditResult.error CWE.ClientTrustProtocol.Failure.unavailableEvidence
) :=
@CWE.ClientTrustExamples.malformed_context_audited

theorem client_trust_actual_observation_accepted : (
CWE.ClientTrustProtocol.interpretObserved
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
    (Option.some CWE.ClientTrustExamples.observation) =
  Except.ok
    ((CWE.ClientTrustProtocol.execute CWE.ClientTrustProtocol.Variant.clientAuthentication
          (Option.some CWE.ClientTrustExamples.environment) CWE.ClientTrustExamples.authenticationAttack
          CWE.ClientTrustProtocol.initial).fst,
      1)
) :=
@CWE.ClientTrustExamples.actual_observation_accepted

theorem client_trust_unknown_environment_not_empty : (
CWE.ClientTrustProtocol.interpretEnvironment Option.none =
    Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownEnvironment ∧
  CWE.ClientTrustProtocol.interpretEnvironment
        (Option.some
          (let __src := CWE.ClientTrustProtocol.snapshotEnvironment CWE.ClientTrustExamples.environment;
          { grants := __src.grants, cookies := Option.none, changes := __src.changes, untrusted := __src.untrusted })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownRegistry ∧
    CWE.ClientTrustProtocol.interpretEnvironment
          (Option.some
            (let __src := CWE.ClientTrustProtocol.snapshotEnvironment CWE.ClientTrustExamples.environment;
            { grants := Option.none, cookies := __src.cookies, changes := __src.changes,
              untrusted := __src.untrusted })) =
        Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownGrants ∧
      CWE.ClientTrustProtocol.interpretEnvironment
            (Option.some
              (let __src := CWE.ClientTrustProtocol.snapshotEnvironment CWE.ClientTrustExamples.environment;
              { grants := __src.grants, cookies := __src.cookies, changes := Option.none,
                untrusted := __src.untrusted })) =
          Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownCapabilities ∧
        CWE.ClientTrustProtocol.interpretEnvironment
              (Option.some
                (let __src := CWE.ClientTrustProtocol.snapshotEnvironment CWE.ClientTrustExamples.environment;
                { grants := __src.grants, cookies := __src.cookies, changes := __src.changes,
                  untrusted := Option.none })) =
            Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownCapabilities ∧
          CWE.ClientTrustProtocol.interpretEnvironment
              (Option.some
                (CWE.ClientTrustProtocol.snapshotEnvironment
                  { grants := [], cookies := [], changes := [], untrusted := [] })) =
            Except.ok { grants := [], cookies := [], changes := [], untrusted := [] }
) :=
@CWE.ClientTrustExamples.unknown_environment_not_empty

theorem client_trust_unknown_environment_error_retained : (
∀
  (history : List (Nat × CWE.ClientTrustProtocol.ObservationAudit)),
  (CWE.ClientTrustProtocol.observeEnvironment 30
        (Option.some
          (let __src := CWE.ClientTrustProtocol.snapshotEnvironment CWE.ClientTrustExamples.environment;
          { grants := __src.grants, cookies := Option.none, changes := __src.changes, untrusted := __src.untrusted }))
        history).snd =
    history ++
      [(30, CWE.ClientTrustProtocol.ObservationAudit.error CWE.ClientTrustProtocol.ObservationFailure.unknownRegistry)]
) :=
@CWE.ClientTrustExamples.unknown_environment_error_retained

theorem client_trust_unknown_observation_error_retained : (
∀
  (history : List (Nat × CWE.ClientTrustProtocol.ObservationAudit)),
  CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial Option.none =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownOutput ∧
    (CWE.ClientTrustProtocol.observe CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack
          CWE.ClientTrustProtocol.initial Option.none history).snd =
      history ++
        [(30, CWE.ClientTrustProtocol.ObservationAudit.error CWE.ClientTrustProtocol.ObservationFailure.unknownOutput)]
) :=
@CWE.ClientTrustExamples.unknown_observation_error_retained

theorem client_trust_foreign_request_refused : (
CWE.ClientTrustProtocol.interpretObserved
      CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
      (Option.some
        (let __src := CWE.ClientTrustExamples.observation;
        { environment := __src.environment,
          request :=
            let __src := CWE.ClientTrustExamples.authenticationAttack;
            {
              context :=
                let __src := CWE.ClientTrustExamples.authenticationAttack.context;
                { occurrence := 31, user := __src.user, target := __src.target, attempt := __src.attempt },
              purpose := __src.purpose, original := __src.original, edit := __src.edit },
          result := __src.result, protectedValue := __src.protectedValue })) =
    Except.error CWE.ClientTrustProtocol.ObservationFailure.requestMismatch ∧
  CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment,
            request :=
              let __src := CWE.ClientTrustExamples.authenticationAttack;
              {
                context :=
                  let __src := CWE.ClientTrustExamples.authenticationAttack.context;
                  { occurrence := __src.occurrence, user := __src.user, target := 41, attempt := __src.attempt },
                purpose := __src.purpose, original := __src.original, edit := __src.edit },
            result := __src.result, protectedValue := __src.protectedValue })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.requestMismatch ∧
    CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment,
            request :=
              let __src := CWE.ClientTrustExamples.authenticationAttack;
              { context := __src.context, purpose := __src.purpose, original := __src.original,
                edit := CWE.ClientTrustProtocol.Edit.keep },
            result := __src.result, protectedValue := __src.protectedValue })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.requestMismatch
) :=
@CWE.ClientTrustExamples.foreign_request_refused

theorem client_trust_foreign_environment_refused : (
CWE.ClientTrustProtocol.interpretObserved
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
    (Option.some
      (let __src := CWE.ClientTrustExamples.observation;
      {
        environment :=
          let __src := CWE.ClientTrustExamples.environment;
          { grants := __src.grants, cookies := [], changes := __src.changes, untrusted := __src.untrusted },
        request := __src.request, result := __src.result, protectedValue := __src.protectedValue })) =
  Except.error CWE.ClientTrustProtocol.ObservationFailure.environmentMismatch
) :=
@CWE.ClientTrustExamples.foreign_environment_refused

theorem client_trust_unknown_execution_details_refused : (
CWE.ClientTrustProtocol.interpretObserved
      CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
      (Option.some
        (let __src := CWE.ClientTrustExamples.observation;
        { environment := __src.environment, request := __src.request,
          result := CWE.ClientTrustProtocol.UnboundResult.executed Option.none (Option.some (30, 7, 40, 0, 1)),
          protectedValue := __src.protectedValue })) =
    Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownChecks ∧
  CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment, request := __src.request,
            result :=
              CWE.ClientTrustProtocol.UnboundResult.executed (Option.some CWE.ClientTrustExamples.authenticationChecks)
                Option.none,
            protectedValue := __src.protectedValue })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownEffect ∧
    CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment, request := __src.request, result := __src.result,
            protectedValue := Option.none })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.unknownState
) :=
@CWE.ClientTrustExamples.unknown_execution_details_refused

theorem client_trust_wrong_protected_effect_refused : (
CWE.ClientTrustProtocol.interpretObserved
      CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
      (Option.some
        (let __src := CWE.ClientTrustExamples.observation;
        { environment := __src.environment, request := __src.request,
          result :=
            CWE.ClientTrustProtocol.UnboundResult.executed (Option.some CWE.ClientTrustExamples.authenticationChecks)
              (Option.some (30, 8, 40, 0, 1)),
          protectedValue := __src.protectedValue })) =
    Except.error CWE.ClientTrustProtocol.ObservationFailure.effectMismatch ∧
  CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment, request := __src.request,
            result :=
              CWE.ClientTrustProtocol.UnboundResult.executed (Option.some CWE.ClientTrustExamples.authenticationChecks)
                (Option.some (30, 7, 41, 0, 1)),
            protectedValue := __src.protectedValue })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.effectMismatch ∧
    CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment
        CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
        (Option.some
          (let __src := CWE.ClientTrustExamples.observation;
          { environment := __src.environment, request := __src.request,
            result :=
              CWE.ClientTrustProtocol.UnboundResult.executed (Option.some CWE.ClientTrustExamples.authenticationChecks)
                (Option.some (30, 7, 40, 0, 2)),
            protectedValue := __src.protectedValue })) =
      Except.error CWE.ClientTrustProtocol.ObservationFailure.effectMismatch
) :=
@CWE.ClientTrustExamples.wrong_protected_effect_refused

theorem client_trust_server_not_reached_cannot_supply_effect : (
CWE.ClientTrustProtocol.interpretObserved
    CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial
    (Option.some
      (let __src := CWE.ClientTrustExamples.observation;
      { environment := __src.environment, request := __src.request,
        result :=
          CWE.ClientTrustProtocol.UnboundResult.executed
            (Option.some
              (let __src := CWE.ClientTrustExamples.authenticationChecks;
              { client := __src.client, serverReached := Bool.false, authentication := __src.authentication,
                cookieValidation := __src.cookieValidation, security := __src.security }))
            (Option.some (30, 7, 40, 0, 1)),
        protectedValue := __src.protectedValue })) =
  Except.error CWE.ClientTrustProtocol.ObservationFailure.inconsistentChecks
) :=
@CWE.ClientTrustExamples.server_not_reached_cannot_supply_effect

theorem client_trust_every_executed_input_is_matched : (
∀ {variant : CWE.ClientTrustProtocol.Variant}
  {env : CWE.ClientTrustProtocol.Environment} {request : CWE.ClientTrustProtocol.Request}
  {state : CWE.ClientTrustProtocol.State} {checks : CWE.ClientTrustProtocol.Checks}
  {event : CWE.ClientTrustProtocol.Effect request},
  (CWE.ClientTrustProtocol.execute variant (Option.some env) request state).fst =
      CWE.ClientTrustProtocol.Result.executed checks event →
    CWE.ClientTrustProtocol.Matches request.purpose request.actual
) :=
@CWE.ClientTrustExamples.every_executed_input_is_matched

theorem client_trust_mismatched_input_observation_refused : (
let request :=
  let __src := CWE.ClientTrustExamples.authenticationAttack;
  { context := __src.context, purpose := CWE.ClientTrustProtocol.Purpose.parameter, original := __src.original,
    edit := __src.edit };
CWE.ClientTrustProtocol.interpretObserved CWE.ClientTrustExamples.environment request CWE.ClientTrustProtocol.initial
    (Option.some
      (let __src := CWE.ClientTrustExamples.observation;
      { environment := __src.environment, request := request, result := __src.result,
        protectedValue := __src.protectedValue })) =
  Except.error CWE.ClientTrustProtocol.ObservationFailure.unexpectedInput
) :=
@CWE.ClientTrustExamples.mismatched_input_observation_refused

theorem client_trust_every_analysis_error_retained : (
∀ (occurrence : Nat) (reason : CWE.ClientTrustProtocol.ObservationFailure) (history : List (Nat × CWE.ClientTrustProtocol.ObservationAudit)), (CWE.ClientTrustProtocol.auditedObservation (α := Unit) occurrence (.error reason) history).2 = history ++ [(occurrence, .error reason)]
) :=
@CWE.ClientTrustExamples.every_analysis_error_retained

theorem client_trust_no_untrusted_actor_not_807 : (
∀ (operation : CWE.ClientTrustProtocol.Operation)
  (env : CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  env.untrusted = [] →
    ¬CWE.RelianceOnUntrustedInputs (CWE.ClientTrustInterpretation.security operation env request state) ()
) :=
@CWE.ClientTrustExamples.no_untrusted_actor_not_807

theorem client_trust_permitted_actual_input_not_807 : (
∀ (operation : CWE.ClientTrustProtocol.Operation)
  (env : CWE.ClientTrustProtocol.Environment) (request : CWE.ClientTrustProtocol.Request)
  (state : CWE.ClientTrustProtocol.State),
  CWE.ClientTrustProtocol.Allowed env request →
    ¬CWE.RelianceOnUntrustedInputs (CWE.ClientTrustInterpretation.security operation env request state) ()
) :=
@CWE.ClientTrustExamples.permitted_actual_input_not_807

end VulnologyTests.Proofs.ClientTrustExamples
