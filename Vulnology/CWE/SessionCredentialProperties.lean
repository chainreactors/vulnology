import Vulnology.CWE.SessionCredentialRuntime
import Vulnology.CWE.SessionTraces

namespace CWE.SessionCredentialRuntime

open SessionProtocol

def Valid (moment : Nat) (state : SessionProtocol.State) : Prop :=
  ∃ session, state.current = some session ∧ state.clock ≤ moment ∧
    session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock

theorem validate_members {moment seen sessions}
    (accepted : validate moment seen sessions = .ok ()) :
    ∀ state ∈ sessions, Valid moment state := by
  induction sessions generalizing seen with
  | nil => simp
  | cons state rest ih =>
    cases current : state.current with
    | none => simp [validate, current] at accepted
    | some session =>
      simp only [validate, current] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · cases accepted
        · rename_i ordered
          split at accepted
          · cases accepted
          · rename_i snapshot
            have well : Valid moment state :=
              ⟨session, current, Nat.le_of_not_gt ordered, by simpa using snapshot⟩
            intro member present
            rcases List.mem_cons.mp present with same | tail
            · exact same ▸ well
            · exact ih accepted member tail

theorem admitted_members {moment inventory sessions}
    (accepted : admit moment inventory = .ok sessions) :
    inventory = some sessions ∧ ∀ state ∈ sessions, Valid moment state := by
  cases inventory with
  | none => simp [admit, CheckedInput.require, bind, Except.bind, Functor.map, Except.map, pure, Except.pure] at accepted
  | some original =>
    cases valid : validate moment [] original with
    | error reason => simp [admit, CheckedInput.require, bind, Except.bind, Functor.map, Except.map, pure, Except.pure, valid] at accepted
    | ok done =>
      cases done
      have same : original = sessions := by simpa [admit, CheckedInput.require, bind, Except.bind, Functor.map, Except.map, pure, Except.pure, valid] using accepted
      subst sessions
      exact ⟨rfl, validate_members valid⟩

theorem revoked_session_inactive (request : Request) (state : SessionProtocol.State) (session : Session)
    (current : state.current = some session) (ordered : state.clock ≤ request.moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (owner : session.identity = request.change.context.identity) :
    (revoke .allSessions request state).current = some { session with active := false } := by
  simpa [revoke, current, owner] using
    handle_required_terminates state session ⟨session.id, request.moment, .revoke⟩
      current ordered snapshot ⟨rfl, Or.inr (Or.inl rfl)⟩

theorem revoked_session_no_readmission (request : Request) (state : SessionProtocol.State) (session : Session)
    (current : state.current = some session) (ordered : state.clock ≤ request.moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (owner : session.identity = request.change.context.identity) :
    NoReadmission (operate .allSessions) (revoke .allSessions request state) session.id :=
  inactive_no_readmission _ { session with active := false }
    (revoked_session_inactive request state session current ordered snapshot owner) rfl

/-- Exact membership in the input-to-output map binds the session state that
was revoked. No lookup default or arbitrarily chosen safe output is used. -/
theorem every_account_session_revoked (request : Request) (inventory : Option (List SessionProtocol.State))
    (sessions : List SessionProtocol.State) (state : SessionProtocol.State) (session : Session)
    (accepted : admit request.moment inventory = .ok sessions)
    (changed : (PasswordChangeProtocol.repaired request.change).Changed)
    (present : state ∈ sessions) (current : state.current = some session)
    (owner : session.identity = request.change.context.identity) :
    evaluate .allSessions inventory request =
      .completed (PasswordChangeProtocol.repaired request.change) (sessions.map (revoke .allSessions request)) ∧
    revoke .allSessions request state ∈ sessions.map (revoke .allSessions request) ∧
    NoReadmission (operate .allSessions) (revoke .allSessions request state) session.id := by
  rcases (admitted_members accepted).2 state present with ⟨actual, known, ordered, snapshot⟩
  have same := Option.some.inj (known.symm.trans current)
  subst actual
  exact ⟨by simp [evaluate, accepted, changed], List.mem_map.mpr ⟨state, present, rfl⟩,
    revoked_session_no_readmission request state session current ordered snapshot owner⟩

theorem different_account_preserved (mode request state session)
    (current : state.current = some session) (other : session.identity ≠ request.change.context.identity) :
    revoke mode request state = state := by simp [revoke, current, other]

theorem unsuccessful_change_preserves_sessions (mode inventory request sessions)
    (accepted : admit request.moment inventory = .ok sessions)
    (unchanged : ¬ (PasswordChangeProtocol.repaired request.change).Changed) :
    evaluate mode inventory request = .completed (PasswordChangeProtocol.repaired request.change) sessions := by
  simp [evaluate, accepted, unchanged]

theorem invalid_inventory_preserves_evidence (mode inventory request failure)
    (invalid : admit request.moment inventory = .error failure) :
    execute mode inventory request [] =
      (.rejected failure inventory, [⟨request.occurrence, .rejected failure⟩]) := by
  simp [execute, evaluate, invalid, AuditedEvaluation.record, summarize]

theorem revocation_survives_arbitrary_actions (request : Request) (state : SessionProtocol.State) (session : Session)
    (trace : List Action) (final : SessionProtocol.State)
    (current : state.current = some session) (ordered : state.clock ≤ request.moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (owner : session.identity = request.change.context.identity)
    (execution : TransitionSystem.Runs
      (fun before action after => Step establish handle before (.action action) after)
      (revoke .allSessions request state) trace final) :
    final.current = some { session with active := false } ∧
      final.protectedValue = (revoke .allSessions request state).protectedValue ∧
      NoReadmission handle final session.id :=
  SessionTraces.inactive_trace _ { session with active := false } trace final
    (revoked_session_inactive request state session current ordered snapshot owner) rfl execution

end CWE.SessionCredentialRuntime
