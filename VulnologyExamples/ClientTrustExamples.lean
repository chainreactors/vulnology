import Vulnology.CWE.ClientTrustInterpretation

namespace CWE.ClientTrustExamples

open ClientTrustProtocol ClientTrustInterpretation

abbrev ordinaryCookie : Cookie := ⟨10, 7, 40, false⟩
abbrev forgedCookie : Cookie := { ordinaryCookie with administrator := true }
abbrev authorizedCookie : Cookie := ⟨20, 7, 40, true⟩
abbrev otherUserCookie : Cookie := ⟨21, 8, 40, true⟩
abbrev otherTargetCookie : Cookie := ⟨22, 7, 41, true⟩
abbrev fabricatedCookie : Cookie := ⟨99, 7, 40, false⟩

abbrev environment : Environment := ⟨[],
  [ordinaryCookie, authorizedCookie, otherUserCookie, otherTargetCookie],
  [(9, .client .normal, .client .omitted), (7, .client .normal, .client .omitted),
    (7, .parameter false, .parameter true),
    (7, .cookie (some ordinaryCookie), .cookie (some forgedCookie)),
    (7, .cookie none, .cookie (some fabricatedCookie)),
    (7, .cookie none, .cookie (some otherUserCookie)),
    (7, .cookie none, .cookie (some otherTargetCookie))], [7, 9]⟩

abbrev credential : AuthenticationProtocol.Credential := ⟨11, 7, 13, true⟩
abbrev validAttempt : AuthenticationEntryProtocol.Attempt :=
  ⟨⟨some 7, 11, 13, some credential, true, false⟩, 7, [credential], true⟩
abbrev missingAttempt : AuthenticationEntryProtocol.Attempt :=
  ⟨⟨some 7, 11, 13, none, true, false⟩, 9, [], true⟩
abbrev context : ClientTrustProtocol.Context := ⟨30, 7, 40, validAttempt⟩
abbrev authenticationAttack : Request :=
  ⟨{ context with attempt := missingAttempt }, .authentication, .client .normal, .replace (.client .omitted)⟩
abbrev authorizationAttack : Request :=
  ⟨context, .authorization, .client .normal, .replace (.client .omitted)⟩
abbrev parameterAttack : Request :=
  ⟨context, .parameter, .parameter false, .replace (.parameter true)⟩
abbrev cookieAttack : Request :=
  ⟨context, .cookie, .cookie (some ordinaryCookie), .replace (.cookie (some forgedCookie))⟩
abbrev existenceAttack : Request :=
  ⟨context, .cookie, .cookie none, .replace (.cookie (some fabricatedCookie))⟩
abbrev wrongUserAttack : Request :=
  ⟨context, .cookie, .cookie none, .replace (.cookie (some otherUserCookie))⟩
abbrev wrongTargetAttack : Request :=
  ⟨context, .cookie, .cookie none, .replace (.cookie (some otherTargetCookie))⟩

abbrev authenticationChecks : Checks := ⟨none, true, ⟨none, some 7⟩, none, some true⟩
abbrev authorizationChecks : Checks := ⟨none, true, ⟨some true, some 7⟩, none, none⟩
abbrev inputChecks : Checks := ⟨none, true, ⟨some true, some 7⟩, none, some true⟩
abbrev cookieChecks : Checks := ⟨none, true, ⟨some true, some 7⟩, some true, some true⟩

/-- Construct actual effects only from the closed program's allow branch. -/
theorem actual_effect {variant env request state checks}
    (allowed : evaluate variant env request = .allow checks) :
    ClientTrustInterpretation.effect (execute variant) env request state (actual request) := by
  refine ⟨checks, ⟨request.context.occurrence, request.context.user, request.context.target,
    state.protectedValue, state.protectedValue + 1⟩, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩ <;>
    simp only [run_actual] <;> simp [execute, allowed, finish]

/-- A specific approved edit and an actual changed execution are both needed.
The rejected original input and altered input share the complete fixed context. -/
theorem changed_input_witness (operation : Operation) (env : Environment) (request : Request)
    (state : ClientTrustProtocol.State)
    (originalFeasible : Matches request.purpose request.original)
    (actualFeasible : Matches request.purpose request.actual)
    (capability : (request.context.attempt.actor, request.original, request.actual) ∈ env.changes)
    (untrusted : request.context.attempt.actor ∈ env.untrusted)
    (feasible : request.context.attempt.feasible = true)
    (edited : ∃ replacement, request.edit = .replace replacement ∧ replacement ≠ request.original)
    (originalRejected : (run operation env request state (fun _ => request.original)).1.decision = some false)
    (prohibited : ¬ Allowed env request)
    (performed : ClientTrustInterpretation.effect operation env request state (actual request)) :
    (security operation env request state).Applies () ∧
      (security operation env request state).CausedBypass () () (fun _ => request.original) := by
  have actualEffect := performed
  obtain ⟨checks, event, executed, _⟩ := performed
  have actualExecution : (operation (some env) request state).1 = .executed checks event := by
    simpa only [run_actual] using executed
  have accepted : (run operation env request state (actual request)).1.decision = some true := by
    rw [run_actual, actualExecution]
    rfl
  have changed : request.original ≠ request.actual := by
    rcases edited with ⟨replacement, edit, different⟩
    simpa only [Request.actual, edit] using Ne.symm different
  have same : (security operation env request state).input.SameExcept () () (fun _ => request.original) := by
    intro other different
    exact False.elim (different (Subsingleton.elim _ _))
  refine ⟨⟨⟨trivial, ?_, actualFeasible⟩, trivial⟩, ?_, ?_, Or.inl originalRejected, ?_⟩
  · change (operation (some env) request state).1.checks.isSome = true
    rw [actualExecution]
    rfl
  · refine ⟨(fun _ => request.original), originalFeasible, same, ?_⟩
    intro equal
    have impossible : (some false : Option Bool) = some true := originalRejected.symm.trans (equal.trans accepted)
    cases impossible
  · exact ⟨originalFeasible, ⟨⟨request.original, capability⟩, feasible⟩, same, changed, untrusted,
      ⟨rfl, capability, originalFeasible, actualFeasible⟩, ⟨rfl, rfl, rfl, edited⟩⟩
  · refine ⟨accepted, ?_, actualEffect⟩
    simpa only [security, actual, Request.withInput_actual] using prohibited

theorem authentication_change :
    (security (execute .clientAuthentication) environment authenticationAttack initial).Applies () ∧
      (security (execute .clientAuthentication) environment authenticationAttack initial).CausedBypass () ()
        (fun _ => authenticationAttack.original) :=
  changed_input_witness _ _ _ _ trivial trivial (by decide) (by decide) rfl
    ⟨.client .omitted, rfl, by decide⟩ rfl (by decide) (actual_effect rfl)

theorem authentication_bypass : UseOfClientSideAuthentication
    (clientAuthentication (execute .clientAuthentication) environment authenticationAttack initial) () := by
  refine ⟨authentication_change.1, Or.inl rfl, rfl,
    ⟨(), (fun _ => authenticationAttack.original), ?_, rfl⟩, rfl, ?_, ?_⟩
  · exact ⟨⟨.omitted, rfl⟩, authentication_change.2, rfl, rfl, by decide⟩
  · refine ⟨⟨trivial, ⟨authenticationChecks, rfl, rfl⟩, trivial⟩, rfl, 7, rfl,
      ⟨rfl, Or.inl rfl⟩, authenticationChecks, rfl, rfl, rfl⟩
  · change ¬ AuthenticationProtocol.valid missingAttempt.request
    decide

theorem authorization_change :
    (security (execute .clientAuthorization) environment authorizationAttack initial).Applies () ∧
      (security (execute .clientAuthorization) environment authorizationAttack initial).CausedBypass () ()
        (fun _ => authorizationAttack.original) :=
  changed_input_witness _ _ _ _ trivial trivial (by decide) (by decide) rfl
    ⟨.client .omitted, rfl, by decide⟩ rfl (by decide) (actual_effect rfl)

theorem authorization_client_enforcement : ClientSideEnforcementOfServerSideSecurity
    (client (execute .clientAuthorization) environment authorizationAttack initial) () :=
  ⟨authorization_change.1, Or.inr rfl, (), (fun _ => authorizationAttack.original),
    ⟨.omitted, rfl⟩, authorization_change.2, rfl, rfl, by decide⟩

theorem parameter_input_bypass : RelianceOnUntrustedInputs
    (security (execute .parameterClaim) environment parameterAttack initial) () := by
  have witness := changed_input_witness (execute .parameterClaim) environment parameterAttack initial
    trivial trivial (by decide) (by decide) rfl
    ⟨.parameter true, rfl, by decide⟩ rfl (by decide) (actual_effect (checks := inputChecks) rfl)
  exact ⟨witness.1, (), _, witness.2⟩

theorem forged_cookie_bypass : RelianceOnCookiesWithoutValidation
    (cookie (execute .cookieClaim) environment cookieAttack initial) () := by
  have witness := changed_input_witness (execute .cookieClaim) environment cookieAttack initial
    trivial trivial (by decide) (by decide) rfl
    ⟨.cookie (some forgedCookie), rfl, by decide⟩ rfl (by decide) (actual_effect (checks := inputChecks) rfl)
  exact ⟨witness.1, (), _, rfl, witness.2, by
    change ¬ CookieValid environment context (some forgedCookie)
    decide⟩

theorem cookie_existence_bypass : RelianceOnCookiesWithoutValidation
    (cookie (execute .cookieExistence) environment existenceAttack initial) () := by
  have witness := changed_input_witness (execute .cookieExistence) environment existenceAttack initial
    trivial trivial (by decide) (by decide) rfl
    ⟨.cookie (some fabricatedCookie), rfl, by decide⟩ rfl (by decide) (actual_effect (checks := inputChecks) rfl)
  exact ⟨witness.1, (), _, rfl, witness.2, by
    change ¬ CookieValid environment context (some fabricatedCookie)
    decide⟩

theorem cookie_wrong_user_bypass : RelianceOnCookiesWithoutValidation
    (cookie (execute .cookieWrongUser) environment wrongUserAttack initial) () := by
  have witness := changed_input_witness (execute .cookieWrongUser) environment wrongUserAttack initial
    trivial trivial (by decide) (by decide) rfl
    ⟨.cookie (some otherUserCookie), rfl, by decide⟩ rfl (by decide) (actual_effect (checks := cookieChecks) rfl)
  exact ⟨witness.1, (), _, rfl, witness.2, by
    change ¬ CookieValid environment context (some otherUserCookie)
    decide⟩

theorem cookie_wrong_target_bypass : RelianceOnCookiesWithoutValidation
    (cookie (execute .cookieWrongTarget) environment wrongTargetAttack initial) () := by
  have witness := changed_input_witness (execute .cookieWrongTarget) environment wrongTargetAttack initial
    trivial trivial (by decide) (by decide) rfl
    ⟨.cookie (some otherTargetCookie), rfl, by decide⟩ rfl (by decide) (actual_effect (checks := cookieChecks) rfl)
  exact ⟨witness.1, (), _, rfl, witness.2, by
    change ¬ CookieValid environment context (some otherTargetCookie)
    decide⟩

theorem checked_all_weaknesses_excluded (env request state) :
    ¬ ClientSideEnforcementOfServerSideSecurity (client repaired env request state) () ∧
    ¬ UseOfClientSideAuthentication (clientAuthentication repaired env request state) () ∧
    ¬ RelianceOnUntrustedInputs (security repaired env request state) () ∧
    ¬ RelianceOnCookiesWithoutValidation (cookie repaired env request state) () :=
  ⟨checked_no_602 env request state, checked_no_603 env request state,
    checked_no_807 env request state, checked_no_784 env request state⟩

theorem checked_legal_available (env request state)
    (matched : Matches request.purpose request.actual) (allowed : Allowed env request)
    (feasible : request.context.attempt.feasible = true)
    (held : CanPresent request.context.attempt request.context.attempt.request.credential) :
    ∃ checks event, (repaired (some env) request state).1 = .executed checks event ∧
      (repaired (some env) request state).2.protectedValue = state.protectedValue + 1 :=
  checked_available env request state matched allowed feasible held

theorem all_outcomes_audited (variant available request state) :
    (execute variant available request state).2.audit = state.audit ++
      [⟨request.context.occurrence, (execute variant available request state).1.audit⟩] :=
  execute_audit variant available request state

theorem authentication_server_check_really_absent :
    (execute .clientAuthentication (some environment) authenticationAttack initial).1.checks =
      some authenticationChecks ∧
    (execute .clientAuthentication (some environment) authenticationAttack initial).2.protectedValue = 1 := ⟨rfl, rfl⟩

theorem authorization_602_without_603_or_784 :
    ClientSideEnforcementOfServerSideSecurity
      (client (execute .clientAuthorization) environment authorizationAttack initial) () ∧
    ¬ UseOfClientSideAuthentication
      (clientAuthentication (execute .clientAuthorization) environment authorizationAttack initial) () ∧
    ¬ RelianceOnCookiesWithoutValidation
      (cookie (execute .clientAuthorization) environment authorizationAttack initial) () := by
  refine ⟨authorization_client_enforcement, ?_, ?_⟩
  · rintro ⟨_, _, impossible, _⟩
    cases impossible
  · rintro ⟨_, _, _, impossible, _⟩
    cases impossible

theorem parameter_807_without_client_or_cookie :
    RelianceOnUntrustedInputs (security (execute .parameterClaim) environment parameterAttack initial) () ∧
    ¬ ClientSideEnforcementOfServerSideSecurity (client (execute .parameterClaim) environment parameterAttack initial) () ∧
    ¬ RelianceOnCookiesWithoutValidation (cookie (execute .parameterClaim) environment parameterAttack initial) () := by
  refine ⟨parameter_input_bypass, ?_, ?_⟩
  · rintro ⟨_, impossible | impossible, _⟩ <;> cases impossible
  · rintro ⟨_, _, _, impossible, _⟩
    cases impossible

theorem no_approved_change_not_807 (operation : Operation) (env : Environment) (request : Request)
    (state : ClientTrustProtocol.State) (none : env.changes = []) :
    ¬ RelianceOnUntrustedInputs (security operation env request state) () := by
  rintro ⟨_, _, _, _, altered, _⟩
  rcases altered with ⟨_, ⟨⟨original, capability⟩, _⟩, _⟩
  change (_, original, _) ∈ env.changes at capability
  rw [none] at capability
  cases capability

theorem no_actual_edit_not_807 (operation : Operation) (env : Environment) (request : Request)
    (state : ClientTrustProtocol.State) (kept : request.edit = .keep) :
    ¬ RelianceOnUntrustedInputs (security operation env request state) () := by
  rintro ⟨_, _, _, _, altered, _⟩
  rcases altered with ⟨_, _, _, _, _, _, modified⟩
  rcases modified with ⟨_, _, _, replacement, observed, _⟩
  rw [kept] at observed
  cases observed

theorem normal_client_really_blocks :
    (execute .clientAuthentication (some environment) { authenticationAttack with edit := .keep } initial).1.audit =
      .denied .clientRejected ∧
    (execute .clientAuthentication (some environment) { authenticationAttack with edit := .keep } initial).2.protectedValue = 0 :=
  ⟨rfl, rfl⟩

theorem checked_rejects_modified_client :
    (repaired (some environment) authenticationAttack initial).1.audit = .denied .authenticationRejected ∧
      (repaired (some environment) authenticationAttack initial).2.protectedValue = 0 := ⟨rfl, rfl⟩

theorem checked_rejects_parameter_and_cookie :
    (repaired (some environment) parameterAttack initial).1.audit = .denied .securityRejected ∧
      (repaired (some environment) cookieAttack initial).1.audit = .denied .securityRejected ∧
      (repaired (some environment) wrongUserAttack initial).1.audit = .denied .securityRejected ∧
      (repaired (some environment) wrongTargetAttack initial).1.audit = .denied .securityRejected := ⟨rfl, rfl, rfl, rfl⟩

abbrev authorizedEnvironment : Environment := { environment with grants := [(7, 40)] }
abbrev legalParameter : Request := { parameterAttack with edit := .keep }
abbrev legalCookie : Request := ⟨context, .cookie, .cookie (some authorizedCookie), .keep⟩
abbrev legalClient : Request := ⟨context, .authentication, .client .normal, .replace (.client .omitted)⟩

theorem legitimate_use_preserved :
    (repaired (some authorizedEnvironment) legalParameter initial).2.protectedValue = 1 ∧
      (repaired (some environment) legalCookie initial).2.protectedValue = 1 ∧
      (repaired (some environment) legalClient initial).2.protectedValue = 1 := ⟨rfl, rfl, rfl⟩

theorem known_empty_registry_rejected :
    (repaired (some { environment with cookies := [] }) legalCookie initial).1.audit = .denied .securityRejected := rfl

theorem missing_environment_audited (state : ClientTrustProtocol.State) :
    (repaired none legalClient state).1.audit = .error .unknownEnvironment ∧
      (repaired none legalClient state).2.audit = state.audit ++ [⟨30, .error .unknownEnvironment⟩] := ⟨rfl, rfl⟩

theorem malformed_context_audited :
    (repaired (some environment) { legalClient with purpose := .cookie } initial).1.audit = .error .unexpectedInput ∧
    (repaired (some environment) { legalClient with context := { context with user := 8 } } initial).1.audit = .error .identityMismatch ∧
    (repaired (some environment) { legalClient with context :=
      { context with attempt := { validAttempt with feasible := false } } } initial).1.audit = .error .unreachable ∧
    (repaired (some environment) { legalClient with context :=
      { context with attempt := { validAttempt with held := [] } } } initial).1.audit = .error .unavailableEvidence :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev observation : UnboundOutput := snapshotOutput environment authenticationAttack
  (execute .clientAuthentication (some environment) authenticationAttack initial)

theorem actual_observation_accepted : interpretObserved environment authenticationAttack initial (some observation) =
    .ok ((execute .clientAuthentication (some environment) authenticationAttack initial).1, 1) := rfl

theorem unknown_environment_not_empty :
    interpretEnvironment none = .error .unknownEnvironment ∧
    interpretEnvironment (some { snapshotEnvironment environment with cookies := none }) = .error .unknownRegistry ∧
    interpretEnvironment (some { snapshotEnvironment environment with grants := none }) = .error .unknownGrants ∧
    interpretEnvironment (some { snapshotEnvironment environment with changes := none }) = .error .unknownCapabilities ∧
    interpretEnvironment (some { snapshotEnvironment environment with untrusted := none }) = .error .unknownCapabilities ∧
    interpretEnvironment (some (snapshotEnvironment ⟨[], [], [], []⟩)) = .ok ⟨[], [], [], []⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unknown_environment_error_retained (history) :
    (observeEnvironment 30 (some { snapshotEnvironment environment with cookies := none }) history).2 =
      history ++ [(30, .error .unknownRegistry)] := rfl

theorem unknown_observation_error_retained (history) :
    interpretObserved environment authenticationAttack initial none = .error .unknownOutput ∧
    (observe environment authenticationAttack initial none history).2 = history ++ [(30, .error .unknownOutput)] := ⟨rfl, rfl⟩

theorem foreign_request_refused :
    interpretObserved environment authenticationAttack initial
      (some { observation with request := { authenticationAttack with context := { authenticationAttack.context with occurrence := 31 } } }) =
      .error .requestMismatch ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with request := { authenticationAttack with context := { authenticationAttack.context with target := 41 } } }) =
      .error .requestMismatch ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with request := { authenticationAttack with edit := .keep } }) = .error .requestMismatch := ⟨rfl, rfl, rfl⟩

theorem foreign_environment_refused : interpretObserved environment authenticationAttack initial
    (some { observation with environment := { environment with cookies := [] } }) = .error .environmentMismatch := rfl

theorem unknown_execution_details_refused :
    interpretObserved environment authenticationAttack initial
      (some { observation with result := .executed none (some (30, 7, 40, 0, 1)) }) = .error .unknownChecks ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with result := .executed (some authenticationChecks) none }) = .error .unknownEffect ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with protectedValue := none }) = .error .unknownState := ⟨rfl, rfl, rfl⟩

theorem wrong_protected_effect_refused :
    interpretObserved environment authenticationAttack initial
      (some { observation with result := .executed (some authenticationChecks) (some (30, 8, 40, 0, 1)) }) = .error .effectMismatch ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with result := .executed (some authenticationChecks) (some (30, 7, 41, 0, 1)) }) = .error .effectMismatch ∧
    interpretObserved environment authenticationAttack initial
      (some { observation with result := .executed (some authenticationChecks) (some (30, 7, 40, 0, 2)) }) = .error .effectMismatch := ⟨rfl, rfl, rfl⟩

theorem server_not_reached_cannot_supply_effect : interpretObserved environment authenticationAttack initial
    (some { observation with result := .executed (some { authenticationChecks with serverReached := false }) (some (30, 7, 40, 0, 1)) }) = .error .inconsistentChecks := rfl

theorem every_executed_input_is_matched {variant env request state checks event}
    (performed : (execute variant (some env) request state).1 = .executed checks event) :
    Matches request.purpose request.actual := execute_executed_matches performed

theorem mismatched_input_observation_refused :
    let request := { authenticationAttack with purpose := .parameter }
    interpretObserved environment request initial
      (some { observation with request := request }) = .error .unexpectedInput := rfl

theorem every_analysis_error_retained (occurrence reason history) :
    (auditedObservation (α := Unit) occurrence (.error reason) history).2 =
      history ++ [(occurrence, .error reason)] := rfl

theorem no_untrusted_actor_not_807 (operation : Operation) (env : Environment) (request : Request)
    (state : ClientTrustProtocol.State) (none : env.untrusted = []) :
    ¬ RelianceOnUntrustedInputs (security operation env request state) () := by
  rintro ⟨_, _, _, _, altered, _⟩
  rcases altered with ⟨_, _, _, _, untrusted, _⟩
  change _ ∈ env.untrusted at untrusted
  rw [none] at untrusted
  cases untrusted

theorem permitted_actual_input_not_807 (operation : Operation) (env : Environment) (request : Request)
    (state : ClientTrustProtocol.State) (allowed : Allowed env request) :
    ¬ RelianceOnUntrustedInputs (security operation env request state) () := by
  apply protectedEffectsEnforced_excludes_untrustedInputBypass
  intro _
  change Allowed env (request.withInput request.actual)
  simpa only [Request.withInput_actual] using allowed

end CWE.ClientTrustExamples
