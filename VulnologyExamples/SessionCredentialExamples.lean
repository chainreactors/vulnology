import Vulnology.CWE.SessionCredentialInterpretation
import VulnologyExamples.SessionExamples
import VulnologyExamples.PasswordChangeExamples

namespace CWE.SessionCredentialExamples

open SessionProtocol SessionCredentialRuntime

abbrev first : SessionProtocol.State := SessionExamples.started
abbrev peerLogin : Login := { SessionExamples.login with session := 22 }
abbrev peerSession : Session := { SessionExamples.original with id := 22 }
abbrev peer : SessionProtocol.State := establish initial peerLogin
abbrev other : SessionProtocol.State := { first with current := some { SessionExamples.original with id := 23, identity := 9 } }
abbrev inventory : Option (List SessionProtocol.State) := some [first, peer, other]
abbrev request : Request := ⟨60, 1, 21,
  { PasswordChangeExamples.request with evidence := PasswordChangeExamples.original }⟩
abbrev changed : PasswordOperationProtocol.ChangeResult := PasswordChangeProtocol.repaired request.change
abbrev outputs (mode : Mode) : List SessionProtocol.State := [first, peer, other].map (revoke mode request)

theorem actual_change : changed.Changed := PasswordChangeExamples.original_password_allows_change

theorem complete_result (mode) : evaluate mode inventory request = .completed changed (outputs mode) := by
  cases mode <;> rfl

theorem peer_authenticated :
    (SessionExamples.lifecycle peerLogin peer peerSession).AuthenticatedSession false 22 7 :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, (SessionExamples.authenticated SessionExamples.settings).2.2.1,
    rfl, (SessionExamples.authenticated SessionExamples.settings).2.2.2.2.1, rfl⟩

abbrev view (mode : Mode) := SessionCredentialInterpretation.model
  (SessionExamples.lifecycle peerLogin peer peerSession) inventory request peer peerSession
  (evaluate mode inventory request) (operate mode)

theorem credential_change_of_same_account (mode) :
    (view mode).credentials.Changed true 7 :=
  ⟨100, 200, ⟨rfl, rfl, changed, outputs mode, complete_result mode, rfl, rfl, rfl⟩, by decide⟩

theorem current_peer (mode) : (view mode).current true 22 :=
  ⟨rfl, rfl, rfl, rfl, [first, peer, other], rfl, by simp⟩

theorem defect_of_unterminated (mode)
    (missing : ¬ (view mode).invalidation.terminated true 22) :
    ImproperSessionInvalidationAfterCredentialChange (view mode) false true 22 :=
  ⟨⟨7, peer_authenticated, rfl, rfl, rfl, by change (0 : Nat) < 1; decide,
    ⟨rfl, rfl, rfl, changed, outputs mode, complete_result mode, actual_change⟩, missing⟩,
    current_peer mode, credential_change_of_same_account mode⟩

theorem initiating_session_only_is_defect :
    ImproperSessionInvalidationAfterCredentialChange (view .initiatingOnly) false true 22 := by
  apply defect_of_unterminated
  rintro ⟨_, change, sessions, after, actual, present, inactive, _⟩
  have same := (SessionCredentialRuntime.Result.completed.inj ((complete_result _).symm.trans actual)).2
  subst sessions
  change after ∈ [revoke .initiatingOnly request first, peer, other] at present
  rcases List.mem_cons.mp present with equal | rest
  · subst after; cases inactive
  · rcases List.mem_cons.mp rest with equal | last
    · subst after; cases inactive
    · have equal := List.mem_singleton.mp last; subst after; cases inactive

theorem no_revocation_is_defect :
    ImproperSessionInvalidationAfterCredentialChange (view .leaveSessions) false true 22 := by
  apply defect_of_unterminated
  rintro ⟨_, change, sessions, after, actual, present, inactive, _⟩
  have same := (SessionCredentialRuntime.Result.completed.inj ((complete_result _).symm.trans actual)).2
  subst sessions
  change after ∈ [first, peer, other] at present
  rcases List.mem_cons.mp present with equal | rest
  · subst after; cases inactive
  · rcases List.mem_cons.mp rest with equal | last
    · subst after; cases inactive
    · have equal := List.mem_singleton.mp last; subst after; cases inactive

theorem flag_without_enforcement_is_defect :
    ImproperSessionInvalidationAfterCredentialChange (view .inactiveFlagOnly) false true 22 := by
  apply defect_of_unterminated
  rintro ⟨_, change, sessions, after, actual, present, inactive, noReadmit⟩
  have same := (SessionCredentialRuntime.Result.completed.inj ((complete_result _).symm.trans actual)).2
  subst sessions
  change after ∈ [revoke .inactiveFlagOnly request first, revoke .inactiveFlagOnly request peer, other] at present
  rcases List.mem_cons.mp present with equal | rest
  · subst after; cases inactive
  · rcases List.mem_cons.mp rest with equal | last
    · subst after
      have denied := noReadmit 2 (by decide)
      exact (by decide : (1 : Nat) ≠ 0) denied
    · have equal := List.mem_singleton.mp last; subst after; cases inactive

theorem protected_no_defect :
    ¬ ImproperSessionInvalidationAfterCredentialChange (view .allSessions) false true 22 :=
  SessionCredentialInterpretation.all_sessions_excludes_1466 _ _ _ _ _

theorem both_own_sessions_revoked :
    (revoke .allSessions request first).current = some { SessionExamples.original with active := false } ∧
    (revoke .allSessions request peer).current = some { peerSession with active := false } := ⟨rfl, rfl⟩

theorem unrelated_account_unchanged : revoke .allSessions request other = other := rfl

theorem peer_reenters_after_partial_revocation :
    (operate .initiatingOnly (revoke .initiatingOnly request peer) ⟨22, 2, .access⟩).protectedValue = 1 := rfl

theorem protected_peer_denied :
    (operate .allSessions (revoke .allSessions request peer) ⟨22, 2, .access⟩).protectedValue = 0 := rfl

theorem flag_only_reenters :
    (operate .inactiveFlagOnly (revoke .inactiveFlagOnly request peer) ⟨22, 2, .access⟩).protectedValue = 1 := rfl

theorem failure_preserves_inventory :
    evaluate .allSessions inventory { request with change := PasswordChangeExamples.request } =
      .completed (PasswordChangeProtocol.repaired PasswordChangeExamples.request) [first, peer, other] := rfl

theorem same_value_is_not_change :
    evaluate .allSessions inventory { request with change := { request.change with replacement := some 100 } } =
      .completed (PasswordChangeProtocol.repaired { request.change with replacement := some 100 })
        [first, peer, other] := rfl

abbrev requestView (actual : Request) := SessionCredentialInterpretation.model
  (SessionExamples.lifecycle peerLogin peer peerSession) inventory actual peer peerSession
  (evaluate .leaveSessions inventory actual) (operate .leaveSessions)

theorem failed_change_is_not_1466 : ¬ ImproperSessionInvalidationAfterCredentialChange
    (requestView { request with change := PasswordChangeExamples.request }) false true 22 := by
  apply SessionCredentialInterpretation.no_completed_change_excludes_1466
  intro change outputs actual
  change SessionCredentialRuntime.Result.completed
    (PasswordChangeProtocol.repaired PasswordChangeExamples.request) [first, peer, other] =
      .completed change outputs at actual
  cases actual
  exact (by decide)

theorem unchanged_value_is_not_1466 : ¬ ImproperSessionInvalidationAfterCredentialChange
    (requestView { request with change := { request.change with replacement := some 100 } }) false true 22 := by
  apply SessionCredentialInterpretation.no_completed_change_excludes_1466
  intro change outputs actual
  change SessionCredentialRuntime.Result.completed
    (PasswordChangeProtocol.repaired { request.change with replacement := some 100 }) [first, peer, other] =
      .completed change outputs at actual
  cases actual
  exact (by decide)

/-- The generic event vocabulary also expresses a username replacement while
retaining the stable account identity. It makes no claim about a username API. -/
abbrev usernameChange : AuthenticationCredentialChange Bool Nat String where
  committed := fun event identity old new =>
    event = true ∧ identity = 7 ∧ old = "previous-name" ∧ new = "replacement-name"

theorem actual_username_change : usernameChange.Changed true 7 :=
  ⟨"previous-name", "replacement-name", ⟨rfl, rfl, rfl, rfl⟩, by decide⟩

theorem username_does_not_change_account_identity : ¬ usernameChange.Changed true 9 := by
  rintro ⟨_, _, ⟨_, impossible, _⟩, _⟩
  cases impossible

theorem unknown_inventory_is_retained : evaluate .allSessions none request = .rejected .unknownInventory none := rfl
theorem duplicate_handle_is_rejected : evaluate .allSessions (some [first, first]) request =
    .rejected .duplicateSession (some [first, first]) := rfl
theorem missing_session_is_rejected : evaluate .allSessions (some [initial]) request =
    .rejected .missingSession (some [initial]) := rfl
theorem regressed_clock_is_rejected : evaluate .allSessions
    (some [{ first with clock := 2 }]) request =
      .rejected .clockRegression (some [{ first with clock := 2 }]) := rfl
theorem invalid_snapshot_is_rejected : evaluate .allSessions
    (some [{ first with current := some { SessionExamples.original with lastActivity := 2 } }]) request =
      .rejected .invalidSnapshot
        (some [{ first with current := some { SessionExamples.original with lastActivity := 2 } }]) := rfl

theorem empty_known_inventory_allows_change : evaluate .allSessions (some []) request = .completed changed [] := rfl

theorem prior_errors_retained (history) : execute .allSessions none request history =
    (.rejected .unknownInventory none, history ++ [⟨60, .rejected .unknownInventory⟩]) := rfl

end CWE.SessionCredentialExamples
