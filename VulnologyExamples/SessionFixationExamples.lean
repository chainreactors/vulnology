import Vulnology.CWE.SessionIdentifierProtocol
import VulnologyExamples.SessionExamples

namespace CWE.SessionFixationExamples

open SessionIdentifierProtocol

abbrev BindingState := SessionIdentifierProtocol.State

inductive Occurrence where
  | origin | association | creation | use
  deriving DecidableEq

structure Origin where
  identifier : Identifier
  actor : Nat
  occurrence : Nat
  deriving DecidableEq

/-- These are approved capabilities and actual observations, never client
request flags. Constructing a Nat token does not establish its knowledge. -/
structure Capabilities where
  origins : List Origin
  association : List (Nat × Nat × Identifier)
  presentation : List (Nat × Identifier)

structure Scenario where
  origin : Origin
  association : Association
  creation : Creation
  use : Use

abbrev authority : Authority := ⟨11, 17⟩
abbrev old : Identifier := ⟨authority, 101⟩
abbrev fresh : Identifier := ⟨authority, 202⟩
abbrev environment : Environment := ⟨authority, some fresh⟩
abbrev origin : Origin := ⟨old, 9, 0⟩
abbrev capabilities : Capabilities := ⟨[origin], [(9, 7, old)], [(9, old), (7, fresh)]⟩
abbrev association : Association := ⟨old, 7, 0, 1, 0⟩
abbrev creation : Creation := ⟨SessionExamples.login, 2, 1⟩
abbrev use : Use := ⟨some old, 9, 1, 3, 0⟩
abbrev scenario : Scenario := ⟨origin, association, creation, use⟩
abbrev selected : BindingState := associate environment initial association
abbrev vulnerable : BindingState := reuse environment selected creation
abbrev clientChanged : BindingState := clientOnlyRotation environment selected creation
abbrev repaired : BindingState := complete environment selected creation

abbrev lifecycle (scenario : Scenario) (created : BindingState) (session : SessionProtocol.Session) :
    SessionLifecycle Occurrence Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  authentication := (AuthenticationExecutionExamples.execution (fun _ => created.core.authentication)).onOccurrences
    (fun _ => scenario.creation.login.attempt)
  moment := fun occurrence => match occurrence with
    | .origin => scenario.origin.occurrence
    | .association => scenario.association.occurrence
    | .creation => scenario.creation.occurrence
    | .use => scenario.use.occurrence
  created := fun occurrence identity => occurrence = .creation ∧
    created.core.audit.head? = some ⟨scenario.creation.login.session, scenario.creation.login.moment, .created⟩ ∧
    created.core.current = some session ∧ identity = session.id
  owner := fun _ => session.identity
  userRelated := fun _ => True

abbrev model (environment : Environment) (initial : BindingState) (capabilities : Capabilities)
    (scenario : Scenario) (session : SessionProtocol.Session)
    (create : Environment → BindingState → Creation → BindingState) :
    SessionIdentifierBinding Occurrence Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat Identifier Authority :=
  let associated := associate environment initial scenario.association
  let created := create environment associated scenario.creation
  let used := serve environment created scenario.use
  {
    lifecycle := lifecycle scenario created session
    inScope := fun _ => True
    actual := fun occurrence => match occurrence with
      | .origin => scenario.origin ∈ capabilities.origins
      | .association => associated.selected = some scenario.association ∧
          associated.audit.head? = some ⟨scenario.association.actor, scenario.association.occurrence,
            scenario.association.moment, environment.authority, .associated⟩
      | .creation => created.core.audit.head? =
          some ⟨scenario.creation.login.session, scenario.creation.login.moment, .created⟩
      | .use => used.audit.head? = some ⟨scenario.use.actor, scenario.use.occurrence, scenario.use.moment,
          environment.authority, .accessed⟩
    role := fun occurrence => match occurrence with
      | .origin => .preauthentication | .association => .association
      | .creation => .authentication | .use => .protectedUse
    identifier := fun occurrence => match occurrence with
      | .origin => some scenario.origin.identifier
      | .association => some scenario.association.identifier
      | .creation => associated.selected.map Association.identifier
      | .use => scenario.use.identifier
    authority := fun occurrence => match occurrence with
      | .origin => scenario.origin.identifier.authority
      | .association => scenario.association.identifier.authority
      | .creation => environment.authority
      | .use => environment.authority
    actor := fun occurrence => match occurrence with
      | .origin => scenario.origin.actor
      | .association => scenario.association.actor
      | .creation => scenario.creation.login.attempt.actor
      | .use => scenario.use.actor
    source := fun occurrence => match occurrence with
      | .origin => none
      | .association => if scenario.association.source = scenario.origin.occurrence then some .origin else none
      | .creation => if scenario.creation.source = scenario.association.occurrence then some .association else none
      | .use => if scenario.use.source = scenario.origin.occurrence then some .origin else none
    known := fun occurrence actor identifier => occurrence = .origin ∧
      scenario.origin ∈ capabilities.origins ∧ scenario.origin.actor = actor ∧ scenario.origin.identifier = identifier
    canAssociate := fun occurrence actor victim identifier => occurrence = .association ∧
      (actor, victim, identifier) ∈ capabilities.association
    canPresent := fun occurrence actor identifier => occurrence = .use ∧
      (actor, identifier) ∈ capabilities.presentation
    bound := fun occurrence identifier identity => occurrence = .creation ∧
      resolve created.aliases identifier = some identity
    resolved := fun occurrence => if occurrence = .use then scenario.use.identifier.bind (resolve created.aliases) else none
    protectedEffect := fun occurrence identity principal => occurrence = .use ∧
      created.core.current = some session ∧ session.id = identity ∧ session.identity = principal ∧
      used.core.protectedValue = created.core.protectedValue + 1 }

abbrev vulnerableModel := model environment initial capabilities scenario SessionExamples.original reuse
abbrev clientChangedModel := model environment initial capabilities scenario SessionExamples.original clientOnlyRotation
abbrev repairedModel := model environment initial capabilities scenario SessionExamples.original complete

theorem authenticated (create : Environment → BindingState → Creation → BindingState)
    (authentication : (create environment selected creation).core.authentication = SessionExamples.started.authentication)
    (current : (create environment selected creation).core.current = some SessionExamples.original)
    (created : (create environment selected creation).core.audit.head? = some ⟨21, 0, .created⟩) :
    (lifecycle scenario (create environment selected creation) SessionExamples.original).AuthenticatedSession .creation 21 7 := by
  refine ⟨⟨rfl, created, current, rfl⟩, rfl, ?_, rfl, ?_, ?_⟩
  · refine ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
      ⟨rfl, Or.inr ⟨⟨11, 7, 13, true⟩, rfl, by simp [scenario, creation, SessionExamples.login]⟩⟩, ?_⟩
    change (create environment selected creation).core.authentication.established = some 7
    rw [authentication]
    rfl
  · exact ⟨7, rfl, ⟨11, 7, 13, true⟩, rfl, rfl, rfl, rfl, rfl⟩
  · change (create environment selected creation).core.authentication.check = some true
    rw [authentication]
    rfl

theorem known_identifier_fixates (create : Environment → BindingState → Creation → BindingState)
    (authentication : (create environment selected creation).core.authentication = SessionExamples.started.authentication)
    (current : (create environment selected creation).core.current = some SessionExamples.original)
    (created : (create environment selected creation).core.audit.head? = some ⟨21, 0, .created⟩)
    (bound : resolve (create environment selected creation).aliases old = some 21)
    (accessed : (serve environment (create environment selected creation) use).audit.head? =
      some ⟨9, 3, 1, authority, .accessed⟩)
    (effect : (serve environment (create environment selected creation) use).core.protectedValue =
      (create environment selected creation).core.protectedValue + 1) :
    SessionFixation (model environment initial capabilities scenario SessionExamples.original create)
      .origin .association .creation .use := by
  refine ⟨⟨by simp [capabilities], ⟨rfl, rfl⟩, created, accessed⟩, ⟨trivial, trivial⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨(by change (0 : Nat) < 1; decide), (by change (1 : Nat) < 2; decide), (by change (2 : Nat) < 3; decide)⟩, ⟨rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, old, 21, 7, rfl, rfl, rfl, rfl,
    ⟨rfl, by simp [capabilities], rfl, rfl⟩,
    ⟨rfl, by simp [capabilities]⟩, ⟨rfl, by simp [capabilities]⟩,
    authenticated create authentication current created, rfl, (by change (9 : Nat) ≠ 7; decide), ⟨rfl, bound⟩, bound,
    rfl, current, rfl, rfl, effect⟩

theorem reused_identifier_fixates : SessionFixation vulnerableModel .origin .association .creation .use :=
  known_identifier_fixates reuse rfl rfl rfl rfl rfl rfl

theorem client_cookie_change_still_fixates : SessionFixation clientChangedModel .origin .association .creation .use :=
  known_identifier_fixates clientOnlyRotation rfl rfl rfl rfl rfl rfl

theorem new_logical_handle_does_not_retire_old_bearer :
    vulnerable.core.current = some SessionExamples.original ∧
    SessionExamples.original.id ≠ old.value ∧ resolve vulnerable.aliases old = some 21 := ⟨rfl, by decide, rfl⟩
theorem cookie_really_changed_but_old_alias_survives :
    clientChanged.client = some fresh ∧ resolve clientChanged.aliases old = some 21 ∧
    (serve environment clientChanged use).core.protectedValue = 1 := ⟨rfl, rfl, rfl⟩
theorem repaired_old_identifier_has_no_effect : (serve environment repaired use).core.protectedValue = 0 := rfl
theorem repaired_fresh_identifier_has_real_effect :
    (serve environment repaired { use with identifier := some fresh, actor := 7 }).core.protectedValue = 1 := rfl
theorem repaired_no_old_readmission : NoReadmission environment repaired old :=
  complete_no_old_readmission environment selected creation association rfl rfl

theorem repaired_excludes_fixation : ¬ SessionFixation repairedModel .origin .association .creation .use := by
  apply retiredPreauthenticationIdentifier_excludes_sessionFixation
  intro identifier session same bound
  have equal : old = identifier := Option.some.inj same
  subst identifier
  have impossible : (none : Option Nat) = some session := bound.2
  cases impossible

theorem all_duplicate_old_aliases_retired :
    resolve (complete environment { selected with aliases := [⟨old, 99⟩, ⟨old, 100⟩] } creation).aliases old = none := rfl
theorem unrelated_alias_preserved :
    resolve (complete environment { selected with aliases := [⟨⟨authority, 303⟩, 99⟩] } creation).aliases
      ⟨authority, 303⟩ = some 99 := rfl
theorem preserved_alias_to_different_handle_cannot_access :
    (serve environment
      (complete environment { selected with aliases := [⟨⟨authority, 303⟩, 99⟩] } creation)
      { use with identifier := some ⟨authority, 303⟩ }).core.protectedValue = 0 ∧
    (serve environment
      (complete environment { selected with aliases := [⟨⟨authority, 303⟩, 99⟩] } creation)
      { use with identifier := some ⟨authority, 303⟩ }).audit.head? =
      some ⟨9, 3, 1, authority, .error (.sessionFailure .unknownSession)⟩ := ⟨rfl, rfl⟩
theorem different_old_bearer_for_same_handle_is_retired :
    resolve (complete environment { selected with aliases := [⟨⟨authority, 303⟩, 21⟩] } creation).aliases
      ⟨authority, 303⟩ = none ∧
    (serve environment
      (complete environment { selected with aliases := [⟨⟨authority, 303⟩, 21⟩] } creation)
      { use with identifier := some ⟨authority, 303⟩ }).core.protectedValue = 0 := ⟨rfl, rfl⟩
theorem retaining_same_handle_alias_would_grant_real_access :
    (serve environment
      (clientOnlyRotation environment { selected with aliases := [⟨⟨authority, 303⟩, 21⟩] } creation)
      { use with identifier := some ⟨authority, 303⟩ }).core.protectedValue = 1 := rfl
theorem logical_revocation_reused_by_wrapper : NoReadmission environment
    { vulnerable with core := SessionProtocol.handle vulnerable.core ⟨21, 1, .logout⟩ } old := by
  apply core_no_readmission environment _ old 21 rfl
  exact SessionProtocol.inactive_no_readmission _ { SessionExamples.original with active := false } rfl rfl
theorem expiry_reused_by_wrapper :
    (serve environment vulnerable { use with moment := 5 }).core.protectedValue = 0 := rfl
theorem revocation_reused_by_wrapper :
    (serve environment { vulnerable with core := SessionProtocol.handle vulnerable.core ⟨21, 1, .revoke⟩ }
      { use with moment := 2 }).core.protectedValue = 0 := rfl

theorem missing_association_is_error : (complete environment initial creation).audit.head? =
    some ⟨7, 2, 0, authority, .error .missingAssociation⟩ := rfl
theorem missing_fresh_is_error : (complete { environment with fresh := none } selected creation).audit.head? =
    some ⟨7, 2, 0, authority, .error .missingFreshIdentifier⟩ := rfl
theorem reused_fresh_is_error : (complete { environment with fresh := some old } selected creation).audit.head? =
    some ⟨7, 2, 0, authority, .error .reusedFreshIdentifier⟩ := rfl
theorem wrong_fresh_issuer_is_error :
    (complete { environment with fresh := some ⟨⟨12, 17⟩, 202⟩ } selected creation).audit.head? =
      some ⟨7, 2, 0, authority, .error .wrongAuthority⟩ := rfl
theorem wrong_fresh_scope_is_error :
    (complete { environment with fresh := some ⟨⟨11, 18⟩, 202⟩ } selected creation).audit.head? =
      some ⟨7, 2, 0, authority, .error .wrongAuthority⟩ := rfl
theorem wrong_association_authority_is_error :
    (associate environment initial { association with identifier := ⟨⟨11, 18⟩, 101⟩ }).audit.head? =
      some ⟨7, 1, 0, authority, .error .wrongAuthority⟩ := rfl
theorem association_clock_error_retained :
    (associate environment { initial with core := { SessionProtocol.initial with clock := 2 } } association).audit.head? =
      some ⟨7, 1, 0, authority, .error .clockRegression⟩ := rfl
theorem wrong_victim_is_error :
    (complete environment { selected with selected := some { association with actor := 8 } } creation).audit.head? =
      some ⟨7, 2, 0, authority, .error .inconsistentSessionResult⟩ := rfl
theorem equal_wall_clock_authentication_succeeds :
    (complete environment selected { creation with login := { creation.login with moment := 0 } }).audit.head? =
      some ⟨7, 2, 0, authority, .authenticated⟩ := rfl
theorem equal_wall_clock_occurrences_can_be_ordered :
    association.moment = creation.login.moment ∧ association.occurrence < creation.occurrence := ⟨rfl, by decide⟩
theorem actual_login_clock_regression_retained :
    (complete environment { selected with core := { selected.core with clock := 2 } } creation).audit.head? =
      some ⟨7, 2, 0, authority, .error (.sessionFailure .clockRegression)⟩ := rfl
theorem authentication_rejection_retained :
    (complete environment selected { creation with login :=
      { creation.login with attempt := { AuthenticationExecutionExamples.missing with actor := 7 } } }).audit.head? =
      some ⟨7, 2, 0, authority, .error (.sessionFailure .authenticationRejected)⟩ := rfl
theorem authenticated_session_cannot_be_silently_replaced :
    (complete environment vulnerable creation).audit.head? =
      some ⟨7, 2, 0, authority, .error (.sessionFailure .sessionExists)⟩ := rfl
theorem missing_identifier_is_error : (serve environment repaired { use with identifier := none }).audit.head? =
    some ⟨9, 3, 1, authority, .error .missingIdentifier⟩ := rfl
theorem unknown_identifier_is_error : (serve environment repaired use).audit.head? =
    some ⟨9, 3, 1, authority, .error .unknownIdentifier⟩ := rfl
theorem wrong_use_authority_is_error :
    (serve environment repaired { use with identifier := some ⟨⟨11, 18⟩, 202⟩ }).audit.head? =
      some ⟨9, 3, 1, authority, .error .wrongAuthority⟩ := rfl
theorem stale_alias_is_explicit_error :
    (serve environment { repaired with aliases := [⟨old, 99⟩] } use).audit.head? =
      some ⟨9, 3, 1, authority, .error (.sessionFailure .unknownSession)⟩ := rfl
theorem use_clock_error_retained :
    (serve environment { repaired with core := { repaired.core with clock := 2 } } use).audit.head? =
      some ⟨9, 3, 1, authority, .error .clockRegression⟩ := rfl
theorem error_history_is_preserved (history) :
    (serve environment { repaired with audit := history } use).audit =
      ⟨9, 3, 1, authority, .error .unknownIdentifier⟩ :: history := rfl
theorem core_error_history_is_preserved :
    (complete environment { selected with core := { selected.core with clock := 2 } } creation).core.audit =
      ⟨21, 0, .error .clockRegression⟩ :: selected.core.audit := rfl
theorem audit_does_not_replace_effect :
    (serve environment vulnerable use).audit.head? = some ⟨9, 3, 1, authority, .accessed⟩ ∧
      (serve environment vulnerable use).core.protectedValue = 1 := ⟨rfl, rfl⟩

theorem unknown_origin_cannot_supply_actual_knowledge : ¬ SessionFixation
    (model environment initial { capabilities with origins := [] } scenario SessionExamples.original reuse)
    .origin .association .creation .use := by
  intro attack
  simpa [model] using attack.actual.1

theorem known_token_without_forcing_is_not_fixation : ¬ SessionFixation
    (model environment initial { capabilities with association := [] } scenario SessionExamples.original reuse)
    .origin .association .creation .use := by
  intro attack
  rcases attack.binding with ⟨_, _, _, _, _, _, _, _, force, _⟩
  simpa using force.2

theorem unpresentable_token_is_not_fixation : ¬ SessionFixation
    (model environment initial { capabilities with presentation := [] } scenario SessionExamples.original reuse)
    .origin .association .creation .use := by
  intro attack
  rcases attack.binding with ⟨_, _, _, _, _, _, _, _, _, presented, _⟩
  simpa using presented.2

theorem disconnected_association_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with association := { association with source := 99 } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have impossible : (none : Option Occurrence) = some .origin := attack.associationSource
  cases impossible

theorem disconnected_creation_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with creation := { creation with source := 99 } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have impossible : (none : Option Occurrence) = some .association := attack.creationSource
  cases impossible

theorem disconnected_use_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with use := { use with source := 99 } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have impossible : (none : Option Occurrence) = some .origin := attack.useSource
  cases impossible

theorem reversed_occurrences_are_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with origin := { origin with occurrence := 4 } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  exact (by decide : ¬ (4 : Nat) < 1) attack.ordered.1

theorem different_origin_authority_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities
      { scenario with origin := { origin with identifier := ⟨⟨11, 18⟩, 101⟩ } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have same : (18 : Nat) = 17 := congrArg Authority.scope attack.sameAuthority.1
  exact (by decide : (18 : Nat) ≠ 17) same

theorem denied_expired_use_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with use := { use with moment := 5 } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have impossible : (some ⟨9, 3, 5, authority, .denied⟩ : Option Audit) =
      some ⟨9, 3, 5, authority, .accessed⟩ := attack.actual.2.2.2
  cases impossible

theorem failed_authentication_is_not_fixation : ¬ SessionFixation
    (model environment initial capabilities { scenario with creation := { creation with login :=
      { creation.login with attempt := { AuthenticationExecutionExamples.missing with actor := 7 } } } }
      SessionExamples.original reuse) .origin .association .creation .use := by
  intro attack
  have impossible : (some ⟨21, 0, .error .authenticationRejected⟩ : Option SessionProtocol.Audit) =
      some ⟨21, 0, .created⟩ := attack.actual.2.2.1
  cases impossible

/-- An independently guessed replacement may be another authentication
weakness. It is not evidence that the original preauthentication id survived. -/
theorem newly_guessed_identifier_can_have_effect :
    (serve environment repaired { use with identifier := some fresh }).core.protectedValue = 1 := rfl
theorem newly_guessed_identifier_is_not_old_identifier_fixation : ¬ SessionFixation
    (model environment initial { capabilities with presentation := [(9, fresh)] }
      { scenario with use := { use with identifier := some fresh } }
      SessionExamples.original complete) .origin .association .creation .use := by
  intro attack
  rcases attack.binding with ⟨identifier, _, _, original, _, _, submitted, _⟩
  have oldEqual : old = identifier := Option.some.inj original
  have freshEqual : fresh = identifier := Option.some.inj submitted
  have impossible : (101 : Nat) = 202 := congrArg Identifier.value (oldEqual.trans freshEqual.symm)
  exact (by decide : (101 : Nat) ≠ 202) impossible

theorem authorized_use_is_not_fixation : ¬ SessionFixation
    { vulnerableModel with lifecycle := { vulnerableModel.lifecycle with authentication :=
      { vulnerableModel.lifecycle.authentication with legitimate := fun _ _ _ => True } } }
    .origin .association .creation .use :=
  protectedEffectsRequireLegitimateActor_excludes_sessionFixation (fun _ _ _ => trivial)

theorem source_label_without_effect_is_not_fixation : ¬ SessionFixation
    { vulnerableModel with protectedEffect := fun _ _ _ => False } .origin .association .creation .use := by
  intro attack
  rcases attack.binding with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, impossible⟩
  exact impossible

theorem wrong_resolved_handle_is_not_fixation : ¬ SessionFixation
    { vulnerableModel with resolved := fun _ => some 22 } .origin .association .creation .use := by
  intro attack
  rcases attack.binding with ⟨identifier, session, _, original, _, _, _, _, _, _, _, _, _, bound, resolved, _⟩
  have sameIdentifier : old = identifier := Option.some.inj original
  subst identifier
  have boundSession : (21 : Nat) = session := Option.some.inj bound.2
  have resolvedSession : (22 : Nat) = session := Option.some.inj resolved
  exact (by decide : (21 : Nat) ≠ 22) (boundSession.trans resolvedSession.symm)

end CWE.SessionFixationExamples
