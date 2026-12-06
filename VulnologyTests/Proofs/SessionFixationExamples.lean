import VulnologyExamples.SessionFixationExamples

namespace VulnologyTests.Proofs.SessionFixationExamples

theorem session_fixation_authenticated : (
∀
  (create :
    CWE.SessionIdentifierProtocol.Environment →
      CWE.SessionFixationExamples.BindingState →
        CWE.SessionIdentifierProtocol.Creation → CWE.SessionFixationExamples.BindingState),
  (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
            CWE.SessionFixationExamples.creation).core.authentication =
      CWE.SessionExamples.started.authentication →
    (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
              CWE.SessionFixationExamples.creation).core.current =
        Option.some CWE.SessionExamples.original →
      (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                  CWE.SessionFixationExamples.creation).core.audit.head? =
          Option.some { session := 21, moment := 0, verdict := CWE.SessionProtocol.Verdict.created } →
        (CWE.SessionFixationExamples.lifecycle CWE.SessionFixationExamples.scenario
              (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                CWE.SessionFixationExamples.creation)
              CWE.SessionExamples.original).AuthenticatedSession
          CWE.SessionFixationExamples.Occurrence.creation 21 7
) :=
CWE.SessionFixationExamples.authenticated

theorem session_fixation_known_identifier_fixates : (
∀
  (create :
    CWE.SessionIdentifierProtocol.Environment →
      CWE.SessionFixationExamples.BindingState →
        CWE.SessionIdentifierProtocol.Creation → CWE.SessionFixationExamples.BindingState),
  (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
            CWE.SessionFixationExamples.creation).core.authentication =
      CWE.SessionExamples.started.authentication →
    (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
              CWE.SessionFixationExamples.creation).core.current =
        Option.some CWE.SessionExamples.original →
      (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                  CWE.SessionFixationExamples.creation).core.audit.head? =
          Option.some { session := 21, moment := 0, verdict := CWE.SessionProtocol.Verdict.created } →
        CWE.SessionIdentifierProtocol.resolve
              (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                  CWE.SessionFixationExamples.creation).aliases
              CWE.SessionFixationExamples.old =
            Option.some 21 →
          (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
                    (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                      CWE.SessionFixationExamples.creation)
                    CWE.SessionFixationExamples.use).audit.head? =
              Option.some
                { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
                  verdict := CWE.SessionIdentifierProtocol.Verdict.accessed } →
            (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
                      (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                        CWE.SessionFixationExamples.creation)
                      CWE.SessionFixationExamples.use).core.protectedValue =
                (create CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
                        CWE.SessionFixationExamples.creation).core.protectedValue +
                  1 →
              CWE.SessionFixation
                (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment
                  CWE.SessionIdentifierProtocol.initial CWE.SessionFixationExamples.capabilities
                  CWE.SessionFixationExamples.scenario CWE.SessionExamples.original create)
                CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
                CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.known_identifier_fixates

theorem session_fixation_reused_identifier_fixates : (
CWE.SessionFixation
  CWE.SessionFixationExamples.vulnerableModel CWE.SessionFixationExamples.Occurrence.origin
  CWE.SessionFixationExamples.Occurrence.association CWE.SessionFixationExamples.Occurrence.creation
  CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.reused_identifier_fixates

theorem session_fixation_client_cookie_change_still_fixates : (
CWE.SessionFixation
  CWE.SessionFixationExamples.clientChangedModel CWE.SessionFixationExamples.Occurrence.origin
  CWE.SessionFixationExamples.Occurrence.association CWE.SessionFixationExamples.Occurrence.creation
  CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.client_cookie_change_still_fixates

theorem session_fixation_new_logical_handle_does_not_retire_old_bearer : (
CWE.SessionFixationExamples.vulnerable.core.current =
    Option.some CWE.SessionExamples.original ∧
  CWE.SessionExamples.original.id ≠ CWE.SessionFixationExamples.old.value ∧
    CWE.SessionIdentifierProtocol.resolve CWE.SessionFixationExamples.vulnerable.aliases
        CWE.SessionFixationExamples.old =
      Option.some 21
) :=
CWE.SessionFixationExamples.new_logical_handle_does_not_retire_old_bearer

theorem session_fixation_cookie_really_changed_but_old_alias_survives : (
CWE.SessionFixationExamples.clientChanged.client =
    Option.some CWE.SessionFixationExamples.fresh ∧
  CWE.SessionIdentifierProtocol.resolve CWE.SessionFixationExamples.clientChanged.aliases
        CWE.SessionFixationExamples.old =
      Option.some 21 ∧
    (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
            CWE.SessionFixationExamples.clientChanged CWE.SessionFixationExamples.use).core.protectedValue =
      1
) :=
CWE.SessionFixationExamples.cookie_really_changed_but_old_alias_survives

theorem session_fixation_repaired_old_identifier_has_no_effect : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        CWE.SessionFixationExamples.use).core.protectedValue =
  0
) :=
CWE.SessionFixationExamples.repaired_old_identifier_has_no_effect

theorem session_fixation_repaired_fresh_identifier_has_real_effect : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := Option.some CWE.SessionFixationExamples.fresh, actor := 7, moment := __src.moment,
          occurrence := __src.occurrence, source := __src.source })).core.protectedValue =
  1
) :=
CWE.SessionFixationExamples.repaired_fresh_identifier_has_real_effect

theorem session_fixation_repaired_no_old_readmission : (
CWE.SessionIdentifierProtocol.NoReadmission
  CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired CWE.SessionFixationExamples.old
) :=
CWE.SessionFixationExamples.repaired_no_old_readmission

theorem session_fixation_repaired_excludes_fixation : (
¬CWE.SessionFixation
    CWE.SessionFixationExamples.repairedModel CWE.SessionFixationExamples.Occurrence.origin
    CWE.SessionFixationExamples.Occurrence.association CWE.SessionFixationExamples.Occurrence.creation
    CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.repaired_excludes_fixation

theorem session_fixation_all_duplicate_old_aliases_retired : (
CWE.SessionIdentifierProtocol.resolve
    (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.selected;
        { core := __src.core, selected := __src.selected,
          aliases :=
            [{ identifier := CWE.SessionFixationExamples.old, session := 99 },
              { identifier := CWE.SessionFixationExamples.old, session := 100 }],
          client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.creation).aliases
    CWE.SessionFixationExamples.old =
  Option.none
) :=
CWE.SessionFixationExamples.all_duplicate_old_aliases_retired

theorem session_fixation_unrelated_alias_preserved : (
CWE.SessionIdentifierProtocol.resolve
    (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.selected;
        { core := __src.core, selected := __src.selected,
          aliases :=
            [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 99 }],
          client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.creation).aliases
    { authority := CWE.SessionFixationExamples.authority, value := 303 } =
  Option.some 99
) :=
CWE.SessionFixationExamples.unrelated_alias_preserved

theorem session_fixation_preserved_alias_to_different_handle_cannot_access : (
(CWE.SessionIdentifierProtocol.serve
          CWE.SessionFixationExamples.environment
          (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
            (let __src := CWE.SessionFixationExamples.selected;
            { core := __src.core, selected := __src.selected,
              aliases :=
                [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 99 }],
              client := __src.client, audit := __src.audit })
            CWE.SessionFixationExamples.creation)
          (let __src := CWE.SessionFixationExamples.use;
          { identifier := Option.some { authority := CWE.SessionFixationExamples.authority, value := 303 },
            actor := __src.actor, moment := __src.moment, occurrence := __src.occurrence,
            source := __src.source })).core.protectedValue =
    0 ∧
  (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
          (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
            (let __src := CWE.SessionFixationExamples.selected;
            { core := __src.core, selected := __src.selected,
              aliases :=
                [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 99 }],
              client := __src.client, audit := __src.audit })
            CWE.SessionFixationExamples.creation)
          (let __src := CWE.SessionFixationExamples.use;
          { identifier := Option.some { authority := CWE.SessionFixationExamples.authority, value := 303 },
            actor := __src.actor, moment := __src.moment, occurrence := __src.occurrence,
            source := __src.source })).audit.head? =
    Option.some
      { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
        verdict :=
          CWE.SessionIdentifierProtocol.Verdict.error
            (CWE.SessionIdentifierProtocol.Failure.sessionFailure CWE.SessionProtocol.Failure.unknownSession) }
) :=
CWE.SessionFixationExamples.preserved_alias_to_different_handle_cannot_access

theorem session_fixation_different_old_bearer_for_same_handle_is_retired : (
CWE.SessionIdentifierProtocol.resolve
      (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
          (let __src := CWE.SessionFixationExamples.selected;
          { core := __src.core, selected := __src.selected,
            aliases :=
              [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 21 }],
            client := __src.client, audit := __src.audit })
          CWE.SessionFixationExamples.creation).aliases
      { authority := CWE.SessionFixationExamples.authority, value := 303 } =
    Option.none ∧
  (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
          (CWE.SessionIdentifierProtocol.complete CWE.SessionFixationExamples.environment
            (let __src := CWE.SessionFixationExamples.selected;
            { core := __src.core, selected := __src.selected,
              aliases :=
                [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 21 }],
              client := __src.client, audit := __src.audit })
            CWE.SessionFixationExamples.creation)
          (let __src := CWE.SessionFixationExamples.use;
          { identifier := Option.some { authority := CWE.SessionFixationExamples.authority, value := 303 },
            actor := __src.actor, moment := __src.moment, occurrence := __src.occurrence,
            source := __src.source })).core.protectedValue =
    0
) :=
CWE.SessionFixationExamples.different_old_bearer_for_same_handle_is_retired

theorem session_fixation_retaining_same_handle_alias_would_grant_real_access : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment
        (CWE.SessionIdentifierProtocol.clientOnlyRotation CWE.SessionFixationExamples.environment
          (let __src := CWE.SessionFixationExamples.selected;
          { core := __src.core, selected := __src.selected,
            aliases :=
              [{ identifier := { authority := CWE.SessionFixationExamples.authority, value := 303 }, session := 21 }],
            client := __src.client, audit := __src.audit })
          CWE.SessionFixationExamples.creation)
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := Option.some { authority := CWE.SessionFixationExamples.authority, value := 303 },
          actor := __src.actor, moment := __src.moment, occurrence := __src.occurrence,
          source := __src.source })).core.protectedValue =
  1
) :=
CWE.SessionFixationExamples.retaining_same_handle_alias_would_grant_real_access

theorem session_fixation_logical_revocation_reused_by_wrapper : (
CWE.SessionIdentifierProtocol.NoReadmission
  CWE.SessionFixationExamples.environment
  (let __src := CWE.SessionFixationExamples.vulnerable;
  {
    core :=
      CWE.SessionProtocol.handle CWE.SessionFixationExamples.vulnerable.core
        { session := 21, moment := 1, command := CWE.SessionProtocol.Command.logout },
    selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
  CWE.SessionFixationExamples.old
) :=
CWE.SessionFixationExamples.logical_revocation_reused_by_wrapper

theorem session_fixation_expiry_reused_by_wrapper : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.vulnerable
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := __src.identifier, actor := __src.actor, moment := 5, occurrence := __src.occurrence,
          source := __src.source })).core.protectedValue =
  0
) :=
CWE.SessionFixationExamples.expiry_reused_by_wrapper

theorem session_fixation_revocation_reused_by_wrapper : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.vulnerable;
        {
          core :=
            CWE.SessionProtocol.handle CWE.SessionFixationExamples.vulnerable.core
              { session := 21, moment := 1, command := CWE.SessionProtocol.Command.revoke },
          selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := __src.identifier, actor := __src.actor, moment := 2, occurrence := __src.occurrence,
          source := __src.source })).core.protectedValue =
  0
) :=
CWE.SessionFixationExamples.revocation_reused_by_wrapper

theorem session_fixation_missing_association_is_error : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
        CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.missingAssociation }
) :=
CWE.SessionFixationExamples.missing_association_is_error

theorem session_fixation_missing_fresh_is_error : (
(CWE.SessionIdentifierProtocol.complete
        (let __src := CWE.SessionFixationExamples.environment;
        { authority := __src.authority, fresh := Option.none })
        CWE.SessionFixationExamples.selected CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.missingFreshIdentifier }
) :=
CWE.SessionFixationExamples.missing_fresh_is_error

theorem session_fixation_reused_fresh_is_error : (
(CWE.SessionIdentifierProtocol.complete
        (let __src := CWE.SessionFixationExamples.environment;
        { authority := __src.authority, fresh := Option.some CWE.SessionFixationExamples.old })
        CWE.SessionFixationExamples.selected CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.reusedFreshIdentifier }
) :=
CWE.SessionFixationExamples.reused_fresh_is_error

theorem session_fixation_wrong_fresh_issuer_is_error : (
(CWE.SessionIdentifierProtocol.complete
        (let __src := CWE.SessionFixationExamples.environment;
        { authority := __src.authority,
          fresh := Option.some { authority := { issuer := 12, scope := 17 }, value := 202 } })
        CWE.SessionFixationExamples.selected CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.wrongAuthority }
) :=
CWE.SessionFixationExamples.wrong_fresh_issuer_is_error

theorem session_fixation_wrong_fresh_scope_is_error : (
(CWE.SessionIdentifierProtocol.complete
        (let __src := CWE.SessionFixationExamples.environment;
        { authority := __src.authority,
          fresh := Option.some { authority := { issuer := 11, scope := 18 }, value := 202 } })
        CWE.SessionFixationExamples.selected CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.wrongAuthority }
) :=
CWE.SessionFixationExamples.wrong_fresh_scope_is_error

theorem session_fixation_wrong_association_authority_is_error : (
(CWE.SessionIdentifierProtocol.associate
        CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
        (let __src := CWE.SessionFixationExamples.association;
        { identifier := { authority := { issuer := 11, scope := 18 }, value := 101 }, actor := __src.actor,
          moment := __src.moment, occurrence := __src.occurrence, source := __src.source })).audit.head? =
  Option.some
    { actor := 7, occurrence := 1, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.wrongAuthority }
) :=
CWE.SessionFixationExamples.wrong_association_authority_is_error

theorem session_fixation_association_clock_error_retained : (
(CWE.SessionIdentifierProtocol.associate
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionIdentifierProtocol.initial;
        {
          core :=
            let __src := CWE.SessionProtocol.initial;
            { clock := 2, current := __src.current, authentication := __src.authentication,
              protectedValue := __src.protectedValue, audit := __src.audit },
          selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.association).audit.head? =
  Option.some
    { actor := 7, occurrence := 1, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.clockRegression }
) :=
CWE.SessionFixationExamples.association_clock_error_retained

theorem session_fixation_wrong_victim_is_error : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.selected;
        { core := __src.core,
          selected :=
            Option.some
              (let __src := CWE.SessionFixationExamples.association;
              { identifier := __src.identifier, actor := 8, moment := __src.moment, occurrence := __src.occurrence,
                source := __src.source }),
          aliases := __src.aliases, client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.inconsistentSessionResult }
) :=
CWE.SessionFixationExamples.wrong_victim_is_error

theorem session_fixation_equal_wall_clock_authentication_succeeds : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
        (let __src := CWE.SessionFixationExamples.creation;
        {
          login :=
            let __src := CWE.SessionFixationExamples.creation.login;
            { session := __src.session, moment := 0, attempt := __src.attempt, timeouts := __src.timeouts,
              bounds := __src.bounds },
          occurrence := __src.occurrence, source := __src.source })).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.authenticated }
) :=
CWE.SessionFixationExamples.equal_wall_clock_authentication_succeeds

theorem session_fixation_equal_wall_clock_occurrences_can_be_ordered : (
CWE.SessionFixationExamples.association.moment =
    CWE.SessionFixationExamples.creation.login.moment ∧
  CWE.SessionFixationExamples.association.occurrence < CWE.SessionFixationExamples.creation.occurrence
) :=
CWE.SessionFixationExamples.equal_wall_clock_occurrences_can_be_ordered

theorem session_fixation_actual_login_clock_regression_retained : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.selected;
        {
          core :=
            let __src := CWE.SessionFixationExamples.selected.core;
            { clock := 2, current := __src.current, authentication := __src.authentication,
              protectedValue := __src.protectedValue, audit := __src.audit },
          selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error
          (CWE.SessionIdentifierProtocol.Failure.sessionFailure CWE.SessionProtocol.Failure.clockRegression) }
) :=
CWE.SessionFixationExamples.actual_login_clock_regression_retained

theorem session_fixation_authentication_rejection_retained : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.selected
        (let __src := CWE.SessionFixationExamples.creation;
        {
          login :=
            let __src := CWE.SessionFixationExamples.creation.login;
            { session := __src.session, moment := __src.moment,
              attempt :=
                let __src := CWE.AuthenticationExecutionExamples.missing;
                { request := __src.request, actor := 7, held := __src.held, feasible := __src.feasible },
              timeouts := __src.timeouts, bounds := __src.bounds },
          occurrence := __src.occurrence, source := __src.source })).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error
          (CWE.SessionIdentifierProtocol.Failure.sessionFailure CWE.SessionProtocol.Failure.authenticationRejected) }
) :=
CWE.SessionFixationExamples.authentication_rejection_retained

theorem session_fixation_authenticated_session_cannot_be_silently_replaced : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.vulnerable
        CWE.SessionFixationExamples.creation).audit.head? =
  Option.some
    { actor := 7, occurrence := 2, moment := 0, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error
          (CWE.SessionIdentifierProtocol.Failure.sessionFailure CWE.SessionProtocol.Failure.sessionExists) }
) :=
CWE.SessionFixationExamples.authenticated_session_cannot_be_silently_replaced

theorem session_fixation_missing_identifier_is_error : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := Option.none, actor := __src.actor, moment := __src.moment, occurrence := __src.occurrence,
          source := __src.source })).audit.head? =
  Option.some
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.missingIdentifier }
) :=
CWE.SessionFixationExamples.missing_identifier_is_error

theorem session_fixation_unknown_identifier_is_error : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        CWE.SessionFixationExamples.use).audit.head? =
  Option.some
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.unknownIdentifier }
) :=
CWE.SessionFixationExamples.unknown_identifier_is_error

theorem session_fixation_wrong_use_authority_is_error : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := Option.some { authority := { issuer := 11, scope := 18 }, value := 202 }, actor := __src.actor,
          moment := __src.moment, occurrence := __src.occurrence, source := __src.source })).audit.head? =
  Option.some
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.wrongAuthority }
) :=
CWE.SessionFixationExamples.wrong_use_authority_is_error

theorem session_fixation_stale_alias_is_explicit_error : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.repaired;
        { core := __src.core, selected := __src.selected,
          aliases := [{ identifier := CWE.SessionFixationExamples.old, session := 99 }], client := __src.client,
          audit := __src.audit })
        CWE.SessionFixationExamples.use).audit.head? =
  Option.some
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
      verdict :=
        CWE.SessionIdentifierProtocol.Verdict.error
          (CWE.SessionIdentifierProtocol.Failure.sessionFailure CWE.SessionProtocol.Failure.unknownSession) }
) :=
CWE.SessionFixationExamples.stale_alias_is_explicit_error

theorem session_fixation_use_clock_error_retained : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.repaired;
        {
          core :=
            let __src := CWE.SessionFixationExamples.repaired.core;
            { clock := 2, current := __src.current, authentication := __src.authentication,
              protectedValue := __src.protectedValue, audit := __src.audit },
          selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.use).audit.head? =
  Option.some
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
      verdict := CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.clockRegression }
) :=
CWE.SessionFixationExamples.use_clock_error_retained

theorem session_fixation_error_history_is_preserved : (
∀ (history : List CWE.SessionIdentifierProtocol.Audit),
  (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.repaired;
        { core := __src.core, selected := __src.selected, aliases := __src.aliases, client := __src.client,
          audit := history })
        CWE.SessionFixationExamples.use).audit =
    { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
        verdict :=
          CWE.SessionIdentifierProtocol.Verdict.error CWE.SessionIdentifierProtocol.Failure.unknownIdentifier } ::
      history
) :=
CWE.SessionFixationExamples.error_history_is_preserved

theorem session_fixation_core_error_history_is_preserved : (
(CWE.SessionIdentifierProtocol.complete
        CWE.SessionFixationExamples.environment
        (let __src := CWE.SessionFixationExamples.selected;
        {
          core :=
            let __src := CWE.SessionFixationExamples.selected.core;
            { clock := 2, current := __src.current, authentication := __src.authentication,
              protectedValue := __src.protectedValue, audit := __src.audit },
          selected := __src.selected, aliases := __src.aliases, client := __src.client, audit := __src.audit })
        CWE.SessionFixationExamples.creation).core.audit =
  { session := 21, moment := 0,
      verdict := CWE.SessionProtocol.Verdict.error CWE.SessionProtocol.Failure.clockRegression } ::
    CWE.SessionFixationExamples.selected.core.audit
) :=
CWE.SessionFixationExamples.core_error_history_is_preserved

theorem session_fixation_audit_does_not_replace_effect : (
(CWE.SessionIdentifierProtocol.serve
          CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.vulnerable
          CWE.SessionFixationExamples.use).audit.head? =
    Option.some
      { actor := 9, occurrence := 3, moment := 1, authority := CWE.SessionFixationExamples.authority,
        verdict := CWE.SessionIdentifierProtocol.Verdict.accessed } ∧
  (CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.vulnerable
          CWE.SessionFixationExamples.use).core.protectedValue =
    1
) :=
CWE.SessionFixationExamples.audit_does_not_replace_effect

theorem session_fixation_unknown_origin_cannot_supply_actual_knowledge : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      (let __src := CWE.SessionFixationExamples.capabilities;
      { origins := [], association := __src.association, presentation := __src.presentation })
      CWE.SessionFixationExamples.scenario CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.unknown_origin_cannot_supply_actual_knowledge

theorem session_fixation_known_token_without_forcing_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      (let __src := CWE.SessionFixationExamples.capabilities;
      { origins := __src.origins, association := [], presentation := __src.presentation })
      CWE.SessionFixationExamples.scenario CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.known_token_without_forcing_is_not_fixation

theorem session_fixation_unpresentable_token_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      (let __src := CWE.SessionFixationExamples.capabilities;
      { origins := __src.origins, association := __src.association, presentation := [] })
      CWE.SessionFixationExamples.scenario CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.unpresentable_token_is_not_fixation

theorem session_fixation_disconnected_association_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin,
        association :=
          let __src := CWE.SessionFixationExamples.association;
          { identifier := __src.identifier, actor := __src.actor, moment := __src.moment,
            occurrence := __src.occurrence, source := 99 },
        creation := __src.creation, use := __src.use })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.disconnected_association_is_not_fixation

theorem session_fixation_disconnected_creation_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin, association := __src.association,
        creation :=
          let __src := CWE.SessionFixationExamples.creation;
          { login := __src.login, occurrence := __src.occurrence, source := 99 },
        use := __src.use })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.disconnected_creation_is_not_fixation

theorem session_fixation_disconnected_use_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin, association := __src.association, creation := __src.creation,
        use :=
          let __src := CWE.SessionFixationExamples.use;
          { identifier := __src.identifier, actor := __src.actor, moment := __src.moment,
            occurrence := __src.occurrence, source := 99 } })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.disconnected_use_is_not_fixation

theorem session_fixation_reversed_occurrences_are_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      {
        origin :=
          let __src := CWE.SessionFixationExamples.origin;
          { identifier := __src.identifier, actor := __src.actor, occurrence := 4 },
        association := __src.association, creation := __src.creation, use := __src.use })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.reversed_occurrences_are_not_fixation

theorem session_fixation_different_origin_authority_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      {
        origin :=
          let __src := CWE.SessionFixationExamples.origin;
          { identifier := { authority := { issuer := 11, scope := 18 }, value := 101 }, actor := __src.actor,
            occurrence := __src.occurrence },
        association := __src.association, creation := __src.creation, use := __src.use })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.different_origin_authority_is_not_fixation

theorem session_fixation_denied_expired_use_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin, association := __src.association, creation := __src.creation,
        use :=
          let __src := CWE.SessionFixationExamples.use;
          { identifier := __src.identifier, actor := __src.actor, moment := 5, occurrence := __src.occurrence,
            source := __src.source } })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.denied_expired_use_is_not_fixation

theorem session_fixation_failed_authentication_is_not_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      CWE.SessionFixationExamples.capabilities
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin, association := __src.association,
        creation :=
          let __src := CWE.SessionFixationExamples.creation;
          {
            login :=
              let __src := CWE.SessionFixationExamples.creation.login;
              { session := __src.session, moment := __src.moment,
                attempt :=
                  let __src := CWE.AuthenticationExecutionExamples.missing;
                  { request := __src.request, actor := 7, held := __src.held, feasible := __src.feasible },
                timeouts := __src.timeouts, bounds := __src.bounds },
            occurrence := __src.occurrence, source := __src.source },
        use := __src.use })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.reuse)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.failed_authentication_is_not_fixation

theorem session_fixation_newly_guessed_identifier_can_have_effect : (
(CWE.SessionIdentifierProtocol.serve
        CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired
        (let __src := CWE.SessionFixationExamples.use;
        { identifier := Option.some CWE.SessionFixationExamples.fresh, actor := __src.actor, moment := __src.moment,
          occurrence := __src.occurrence, source := __src.source })).core.protectedValue =
  1
) :=
CWE.SessionFixationExamples.newly_guessed_identifier_can_have_effect

theorem session_fixation_newly_guessed_identifier_is_not_old_identifier_fixation : (
¬CWE.SessionFixation
    (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial
      (let __src := CWE.SessionFixationExamples.capabilities;
      { origins := __src.origins, association := __src.association,
        presentation := [(9, CWE.SessionFixationExamples.fresh)] })
      (let __src := CWE.SessionFixationExamples.scenario;
      { origin := __src.origin, association := __src.association, creation := __src.creation,
        use :=
          let __src := CWE.SessionFixationExamples.use;
          { identifier := Option.some CWE.SessionFixationExamples.fresh, actor := __src.actor, moment := __src.moment,
            occurrence := __src.occurrence, source := __src.source } })
      CWE.SessionExamples.original CWE.SessionIdentifierProtocol.complete)
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.newly_guessed_identifier_is_not_old_identifier_fixation

theorem session_fixation_authorized_use_is_not_fixation : (
¬CWE.SessionFixation
    (let __src := CWE.SessionFixationExamples.vulnerableModel;
    {
      lifecycle :=
        let __src := CWE.SessionFixationExamples.vulnerableModel.lifecycle;
        { toStrict := __src.toStrict,
          authentication :=
            let __src := CWE.SessionFixationExamples.vulnerableModel.lifecycle.authentication;
            { authentication := __src.authentication, actor := __src.actor, legitimate := fun x x x => True,
              feasible := __src.feasible, canPresent := __src.canPresent, establishes := __src.establishes },
          moment := __src.moment, created := __src.created, owner := __src.owner, userRelated := __src.userRelated },
      inScope := __src.inScope, actual := __src.actual, role := __src.role, identifier := __src.identifier,
      authority := __src.authority, actor := __src.actor, source := __src.source, known := __src.known,
      canAssociate := __src.canAssociate, canPresent := __src.canPresent, bound := __src.bound,
      resolved := __src.resolved, protectedEffect := __src.protectedEffect })
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.authorized_use_is_not_fixation

theorem session_fixation_source_label_without_effect_is_not_fixation : (
¬CWE.SessionFixation
    (let __src := CWE.SessionFixationExamples.vulnerableModel;
    { lifecycle := __src.lifecycle, inScope := __src.inScope, actual := __src.actual, role := __src.role,
      identifier := __src.identifier, authority := __src.authority, actor := __src.actor, source := __src.source,
      known := __src.known, canAssociate := __src.canAssociate, canPresent := __src.canPresent, bound := __src.bound,
      resolved := __src.resolved, protectedEffect := fun x x x => False })
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.source_label_without_effect_is_not_fixation

theorem session_fixation_wrong_resolved_handle_is_not_fixation : (
¬CWE.SessionFixation
    (let __src := CWE.SessionFixationExamples.vulnerableModel;
    { lifecycle := __src.lifecycle, inScope := __src.inScope, actual := __src.actual, role := __src.role,
      identifier := __src.identifier, authority := __src.authority, actor := __src.actor, source := __src.source,
      known := __src.known, canAssociate := __src.canAssociate, canPresent := __src.canPresent, bound := __src.bound,
      resolved := fun x => Option.some 22, protectedEffect := __src.protectedEffect })
    CWE.SessionFixationExamples.Occurrence.origin CWE.SessionFixationExamples.Occurrence.association
    CWE.SessionFixationExamples.Occurrence.creation CWE.SessionFixationExamples.Occurrence.use
) :=
CWE.SessionFixationExamples.wrong_resolved_handle_is_not_fixation

theorem session_fixation_resolve_retire_same : (
∀ (aliases : List CWE.SessionIdentifierProtocol.Alias)
  (identifier : CWE.SessionIdentifierProtocol.Identifier),
  CWE.SessionIdentifierProtocol.resolve (CWE.SessionIdentifierProtocol.retire aliases identifier) identifier =
    Option.none
) :=
CWE.SessionIdentifierProtocol.resolve_retire_same

theorem session_fixation_retired_handle_cannot_resolve : (
∀ (aliases : List CWE.SessionIdentifierProtocol.Alias)
  (session : Nat) (old identifier : CWE.SessionIdentifierProtocol.Identifier),
  CWE.SessionIdentifierProtocol.resolve
      (CWE.SessionIdentifierProtocol.retire (CWE.SessionIdentifierProtocol.retireSession aliases session) old)
      identifier ≠
    Option.some session
) :=
CWE.SessionIdentifierProtocol.retired_handle_cannot_resolve

theorem session_fixation_unresolved_no_readmission : (
∀
  (environment : CWE.SessionIdentifierProtocol.Environment) (state : CWE.SessionIdentifierProtocol.State)
  (identifier : CWE.SessionIdentifierProtocol.Identifier),
  CWE.SessionIdentifierProtocol.resolve state.aliases identifier = Option.none →
    CWE.SessionIdentifierProtocol.NoReadmission environment state identifier
) :=
CWE.SessionIdentifierProtocol.unresolved_no_readmission

theorem session_fixation_core_no_readmission : (
∀ (environment : CWE.SessionIdentifierProtocol.Environment)
  (state : CWE.SessionIdentifierProtocol.State) (identifier : CWE.SessionIdentifierProtocol.Identifier) (session : Nat),
  CWE.SessionIdentifierProtocol.resolve state.aliases identifier = Option.some session →
    CWE.SessionProtocol.NoReadmission CWE.SessionProtocol.handle state.core session →
      CWE.SessionIdentifierProtocol.NoReadmission environment state identifier
) :=
CWE.SessionIdentifierProtocol.core_no_readmission

theorem session_fixation_complete_retires : (
∀ (environment : CWE.SessionIdentifierProtocol.Environment)
  (state : CWE.SessionIdentifierProtocol.State) (request : CWE.SessionIdentifierProtocol.Creation)
  (selection : CWE.SessionIdentifierProtocol.Association),
  state.selected = Option.some selection →
    CWE.SessionIdentifierProtocol.resolve (CWE.SessionIdentifierProtocol.complete environment state request).aliases
          selection.identifier =
        Option.none ∨
      (CWE.SessionIdentifierProtocol.complete environment state request).aliases = state.aliases
) :=
CWE.SessionIdentifierProtocol.complete_retires

theorem session_fixation_complete_no_old_readmission : (
∀
  (environment : CWE.SessionIdentifierProtocol.Environment) (state : CWE.SessionIdentifierProtocol.State)
  (request : CWE.SessionIdentifierProtocol.Creation) (selection : CWE.SessionIdentifierProtocol.Association),
  state.selected = Option.some selection →
    CWE.SessionIdentifierProtocol.resolve state.aliases selection.identifier = Option.none →
      CWE.SessionIdentifierProtocol.NoReadmission environment
        (CWE.SessionIdentifierProtocol.complete environment state request) selection.identifier
) :=
CWE.SessionIdentifierProtocol.complete_no_old_readmission

theorem case_384_retired_identifier_with_a_separate_timeout_transition : (
open CWE CWE.SessionProtocol CWE.SessionFixationExamples in
  let manager := { (SessionExamples.managementModel SessionExamples.login SessionExamples.started
    SessionExamples.original establish ignoreTimeout) with lifecycle := repairedModel.lifecycle }
  ¬ SessionFixation repairedModel .origin .association .creation .use ∧ ImproperSessionManagement manager .creation
) :=
open CWE CWE.SessionProtocol CWE.SessionFixationExamples in by
  refine ⟨repaired_excludes_fixation, ?_⟩
  obtain ⟨s, trace, state, event, next, created, _, _, run, bound, actual, rejected⟩ :=
    SessionExamples.bad_runtime_is_management_defect
  exact ⟨s, trace, state, event, next, ⟨rfl, rfl, rfl, created.2.2.2⟩, trivial, trivial,
    run, bound, actual, rejected⟩

end VulnologyTests.Proofs.SessionFixationExamples
