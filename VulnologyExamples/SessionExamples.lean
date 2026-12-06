import Vulnology.CWE.SessionProtocol
import VulnologyExamples.AuthenticationExecutionExamples

namespace CWE.SessionExamples

open SessionProtocol

abbrev limits : Bounds := ⟨5, 20⟩
abbrev settings : Timeouts := ⟨some 5, some 20⟩
abbrev login : Login :=
  ⟨21, 0, ⟨AuthenticationExamples.authentic, 7, [⟨11, 7, 13, true⟩], true⟩, settings, limits⟩
abbrev original : Session := ⟨21, 7, 0, 0, settings, true⟩
abbrev started : SessionProtocol.State := establish initial login
abbrev idle : Action := ⟨21, 5, .access⟩
abbrev absolute : Action := ⟨21, 20, .access⟩
abbrev logout : Action := ⟨21, 1, .logout⟩

/-- Occurrence order is the causal create-then-handle invocation chain, not
wall-clock strictness or log position. Equal clock readings may be ordered. -/
abbrev lifecycle (creation : Login) (created : SessionProtocol.State) (session : Session) :
    SessionLifecycle Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  authentication := (AuthenticationExecutionExamples.execution (fun _ => created.authentication)).onOccurrences
    (fun _ => creation.attempt)
  moment := fun occurrence => if occurrence then 1 else 0
  created := fun occurrence identity => occurrence = false ∧
    created.audit.head? = some ⟨creation.session, creation.moment, .created⟩ ∧
    created.current = some session ∧ identity = session.id
  owner := fun _ => session.identity
  userRelated := fun _ => True

abbrev timeoutModel (creation : Login) (created : SessionProtocol.State) (session : Session) :
    SessionTimeoutConfiguration Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  lifecycle := lifecycle creation created session
  inScope := fun occurrence identity => occurrence = false ∧ identity = session.id
  required := fun _ _ _ => True
  configured := fun _ _ => session.timeouts.value
  maximum := fun _ _ => creation.bounds.maximum

abbrev invalidationModel (creation : Login) (created : SessionProtocol.State) (session : Session)
    (before : SessionProtocol.State) (prior : Session) (action : Action)
    (operate : SessionProtocol.State → Action → SessionProtocol.State) :
    SessionInvalidation Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  lifecycle := lifecycle creation created session
  inScope := fun occurrence => occurrence = true
  reached := fun _ => True
  session := fun occurrence => if occurrence then some action.session else none
  required := fun occurrence identity => occurrence = true ∧ identity = prior.id ∧
    before.current = some prior ∧ before.clock ≤ action.moment ∧
    (prior.created ≤ prior.lastActivity ∧ prior.lastActivity ≤ before.clock) ∧ prior.Required action
  terminated := fun occurrence identity => occurrence = true ∧ NoReadmission operate (operate before action) identity

abbrev managementModel (creation : Login) (created : SessionProtocol.State) (session : Session)
    (create : SessionProtocol.State → Login → SessionProtocol.State)
    (operate : SessionProtocol.State → Action → SessionProtocol.State) :
    SessionManagement Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat SessionProtocol.State Event where
  lifecycle := lifecycle creation created session
  inScope := fun _ => True
  initial := initial
  actual := Step create operate
  contract := Step establish handle
  session := fun event => some event.session

theorem authenticated (timeouts : Timeouts) :
    (lifecycle { login with timeouts := timeouts } (uncheckedEstablish initial { login with timeouts := timeouts })
      { original with timeouts := timeouts }).AuthenticatedSession false 21 7 := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_, rfl⟩
  · exact ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
      ⟨rfl, Or.inr ⟨⟨11, 7, 13, true⟩, rfl, by simp [login]⟩⟩, rfl⟩
  · exact ⟨7, rfl, ⟨11, 7, 13, true⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem legitimate_creation_usable : started.current = some original := rfl

theorem valid_session_access_has_effect :
    (handle started ⟨21, 1, .access⟩).protectedValue = started.protectedValue + 1 := rfl

theorem known_missing_inactivity : InsufficientSessionTimeout
    (timeoutModel { login with timeouts := ⟨none, some 20⟩ }
      (uncheckedEstablish initial { login with timeouts := ⟨none, some 20⟩ })
      { original with timeouts := ⟨none, some 20⟩ }) false 21 :=
  ⟨7, .inactivity, authenticated _, ⟨rfl, rfl⟩, trivial, Or.inl rfl⟩

theorem known_missing_absolute : InsufficientSessionTimeout
    (timeoutModel { login with timeouts := ⟨some 5, none⟩ }
      (uncheckedEstablish initial { login with timeouts := ⟨some 5, none⟩ })
      { original with timeouts := ⟨some 5, none⟩ }) false 21 :=
  ⟨7, .absolute, authenticated _, ⟨rfl, rfl⟩, trivial, Or.inl rfl⟩

theorem excessive_inactivity : InsufficientSessionTimeout
    (timeoutModel { login with timeouts := ⟨some 6, some 20⟩ }
      (uncheckedEstablish initial { login with timeouts := ⟨some 6, some 20⟩ })
      { original with timeouts := ⟨some 6, some 20⟩ }) false 21 :=
  ⟨7, .inactivity, authenticated _, ⟨rfl, rfl⟩, trivial, Or.inr ⟨6, rfl, by decide⟩⟩

theorem excessive_absolute : InsufficientSessionTimeout
    (timeoutModel { login with timeouts := ⟨some 5, some 21⟩ }
      (uncheckedEstablish initial { login with timeouts := ⟨some 5, some 21⟩ })
      { original with timeouts := ⟨some 5, some 21⟩ }) false 21 :=
  ⟨7, .absolute, authenticated _, ⟨rfl, rfl⟩, trivial, Or.inr ⟨21, rfl, by decide⟩⟩

theorem bounded_creation_no_1463 (state creation session) :
    ¬ InsufficientSessionTimeout (timeoutModel creation (establish state creation) session) false session.id := by
  rintro ⟨_, kind, authenticated, _, _, flaw⟩
  rcases establish_created authenticated.1.2.1 with ⟨approved, identity, current⟩
  have same := Option.some.inj (authenticated.1.2.2.1.symm.trans current)
  subst session
  have bounded := approved_for_kind approved kind
  rcases bounded with ⟨value, configured, maximum⟩
  rcases flaw with absent | ⟨excessive, actual, tooLarge⟩
  · change creation.timeouts.value kind = none at absent
    rw [absent] at configured
    cases configured
  · have equal := Option.some.inj (configured.symm.trans actual)
    subst excessive
    exact Nat.not_lt_of_ge maximum tooLarge

theorem correct_timeout_configuration_no_1463 :
    ¬ InsufficientSessionTimeout (timeoutModel login started original) false 21 :=
  bounded_creation_no_1463 initial login original

theorem checked_creation_rejects_missing_timeout :
    (establish initial { login with timeouts := ⟨none, some 20⟩ }).audit.head? =
      some ⟨21, 0, .error .timeoutPolicy⟩ := rfl

theorem ignored_idle_expiration : ImproperSessionInvalidation
    (invalidationModel login started original started original idle ignoreTimeout) false true 21 := by
  refine ⟨7, authenticated settings, rfl, trivial, rfl, (by change (0 : Nat) < 1; decide),
    ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, ?_⟩, ?_⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨5, rfl, by decide⟩))⟩
  · intro terminated
    have denied := terminated.2 5 (by decide)
    exact (by decide : (2 : Nat) ≠ 1) denied

theorem expired_session_has_real_effect : (ignoreTimeout started idle).protectedValue = 1 := rfl

theorem ignored_absolute_expiration : ImproperSessionInvalidation
    (invalidationModel login started original started original absolute ignoreTimeout) false true 21 := by
  refine ⟨7, authenticated settings, rfl, trivial, rfl, (by change (0 : Nat) < 1; decide),
    ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, ?_⟩, ?_⟩
  · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨20, rfl, by decide⟩))⟩
  · intro terminated
    have denied := terminated.2 20 (by decide)
    exact (by decide : (2 : Nat) ≠ 1) denied

theorem client_logout_is_not_termination : ImproperSessionInvalidation
    (invalidationModel login started original started original logout clientOnlyLogout) false true 21 := by
  refine ⟨7, authenticated settings, rfl, trivial, rfl, (by change (0 : Nat) < 1; decide),
    ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
  intro terminated
  have denied := terminated.2 1 (by decide)
  exact (by decide : (1 : Nat) ≠ 0) denied

theorem client_logout_allows_later_access :
    (clientOnlyLogout (clientOnlyLogout started logout) ⟨21, 2, .access⟩).protectedValue = 1 := rfl

theorem inactive_flag_is_not_effective_termination : ImproperSessionInvalidation
    (invalidationModel login started original started original logout ignoreActive) false true 21 := by
  refine ⟨7, authenticated settings, rfl, trivial, rfl, (by change (0 : Nat) < 1; decide),
    ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
  intro terminated
  have denied := terminated.2 1 (by decide)
  exact (by decide : (1 : Nat) ≠ 0) denied

theorem inactive_flag_still_has_real_effect :
    (ignoreActive started logout).current = some { original with active := false } ∧
      (ignoreActive (ignoreActive started logout) ⟨21, 2, .access⟩).protectedValue = 1 := ⟨rfl, rfl⟩

theorem checked_runtime_no_1464 (creation created session before prior action) :
    ¬ ImproperSessionInvalidation (invalidationModel creation created session before prior action handle)
      false true session.id := by
  apply requiredSessionTermination_excludes_improperInvalidation
  rintro ⟨trigger, same, current, ordered, snapshot, required⟩
  refine ⟨trigger, ?_⟩
  have terminated := handle_required_terminates before prior action current ordered snapshot required
  have noUse := inactive_no_readmission (handle before action) { prior with active := false } terminated rfl
  simpa [same] using noUse

theorem inactive_flag_cannot_authorize_effect : NoReadmission handle
    { started with current := some { original with active := false } } 21 :=
  inactive_no_readmission { started with current := some { original with active := false } }
    { original with active := false } rfl rfl

theorem expired_access_rejected : (handle started idle).protectedValue = 0 := rfl
theorem logout_access_rejected : (handle (handle started logout) ⟨21, 2, .access⟩).protectedValue = 0 := rfl
theorem revocation_access_rejected :
    (handle (handle started ⟨21, 1, .revoke⟩) ⟨21, 2, .access⟩).protectedValue = 0 := rfl
theorem idle_activity_refreshes_only_inactivity :
    (handle (handle started ⟨21, 3, .access⟩) ⟨21, 7, .access⟩).protectedValue = 2 := rfl
theorem activity_does_not_extend_absolute :
    (handle (handle (handle (handle (handle started ⟨21, 4, .access⟩)
      ⟨21, 8, .access⟩) ⟨21, 12, .access⟩) ⟨21, 16, .access⟩) ⟨21, 20, .access⟩).protectedValue = 4 := rfl
theorem just_before_idle_deadline_usable : (handle started ⟨21, 4, .access⟩).protectedValue = 1 := rfl
theorem unrelated_session_cannot_use_or_terminate :
    (handle started ⟨22, 1, .access⟩).protectedValue = 0 ∧
      (handle started ⟨22, 1, .logout⟩).current = some original := ⟨rfl, rfl⟩

theorem wrong_session_is_not_this_invalidation : ¬ ImproperSessionInvalidation
    (invalidationModel login started original started original ⟨22, 1, .logout⟩ clientOnlyLogout) false true 21 := by
  rintro ⟨_, _, _, _, wrong, _⟩
  cases wrong

theorem failed_authentication_does_not_create_timeout_defect (session : Session) :
    ¬ InsufficientSessionTimeout
      (timeoutModel { login with attempt := AuthenticationExecutionExamples.missing }
        (uncheckedEstablish initial { login with attempt := AuthenticationExecutionExamples.missing }) session) false session.id := by
  rintro ⟨_, _, established, _⟩
  have created := established.1.2.1
  cases created

theorem zero_timeout_is_immediate_not_missing :
    (handle (uncheckedEstablish initial { login with timeouts := ⟨some 0, some 20⟩ }) ⟨21, 0, .access⟩).protectedValue = 0 := rfl

theorem checked_management_no_1462 (creation created session) :
    ¬ ImproperSessionManagement (managementModel creation created session establish handle) false :=
  compliantTransitions_exclude_improperSessionManagement (fun _ _ _ actual => actual)

theorem bad_creation_is_management_defect : ImproperSessionManagement
    (managementModel { login with timeouts := ⟨none, some 20⟩ }
      (uncheckedEstablish initial { login with timeouts := ⟨none, some 20⟩ })
      { original with timeouts := ⟨none, some 20⟩ } uncheckedEstablish handle) false := by
  refine ⟨21, [], initial, .login { login with timeouts := ⟨none, some 20⟩ },
    uncheckedEstablish initial { login with timeouts := ⟨none, some 20⟩ },
    ⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, .nil _, rfl, rfl, ?_⟩
  intro accepted
  have same := congrArg SessionProtocol.State.current accepted
  cases same

theorem bad_runtime_is_management_defect : ImproperSessionManagement
    (managementModel login started original establish ignoreTimeout) false := by
  refine ⟨21, [.login login], started, .action idle, ignoreTimeout started idle,
    ⟨rfl, rfl, rfl, rfl⟩, trivial, trivial, .cons rfl (.nil _), rfl, rfl, ?_⟩
  intro accepted
  have same := congrArg SessionProtocol.State.protectedValue accepted
  exact (by decide : (1 : Nat) ≠ 0) same

theorem clock_error_retained :
    (handle (handle started ⟨21, 2, .tick⟩) ⟨21, 1, .access⟩).audit.head? =
      some ⟨21, 1, .error .clockRegression⟩ := rfl
theorem missing_session_error_retained :
    (handle initial ⟨21, 1, .access⟩).audit.head? = some ⟨21, 1, .error .unknownSession⟩ := rfl
theorem inconsistent_snapshot_error_retained :
    (handle { started with current := some { original with lastActivity := 2 } } ⟨21, 3, .access⟩).audit.head? =
      some ⟨21, 3, .error .invalidSnapshot⟩ := rfl
theorem unknown_observation_is_error : interpretObserved 21 none = .error .unknownState := rfl
theorem known_observation : interpretObserved 21 (some (snapshot started)) = .ok started := rfl
theorem unknown_configuration_is_error : interpretObserved 21
    (some { snapshot started with current := some ⟨21, 7, 0, 0, none, some true⟩ }) =
      .error .unknownConfiguration := rfl
theorem unknown_activity_is_error : interpretObserved 21
    (some { snapshot started with current := some ⟨21, 7, 0, 0, some settings, none⟩ }) =
      .error .unknownActivity := rfl
theorem wrong_session_observation_is_error : interpretObserved 22 (some (snapshot started)) = .error .wrongSession := rfl
theorem observation_error_retained (history) :
    (observe 21 none history).2 = history ++ [(21, .unknownState)] := rfl

end CWE.SessionExamples
