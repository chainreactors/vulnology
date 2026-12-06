import Vulnology.CWE.SessionCredentialModel
import Vulnology.CWE.SessionCredentialProperties

namespace CWE.SessionCredentialInterpretation

open SessionProtocol SessionCredentialRuntime

/-- Interpret the complete actual result, never a caller-supplied changed or
terminated label. Inventory completeness is approved by the host; each chosen
session must occur in that exact inventory and have an actual current state. -/
abbrev model (lifecycle : SessionLifecycle Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat)
    (inventory : Option (List SessionProtocol.State)) (request : Request) (before : SessionProtocol.State) (session : Session)
    (result : SessionCredentialRuntime.Result) (operation : SessionProtocol.State → Action → SessionProtocol.State) :
    SessionCredentialInvalidation Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat Nat where
  invalidation := {
    lifecycle := lifecycle
    inScope := fun occurrence => occurrence = true
    reached := fun occurrence => occurrence = true
    session := fun occurrence => if occurrence then some session.id else none
    required := fun occurrence identity => occurrence = true ∧ identity = session.id ∧
      session.identity = request.change.context.identity ∧
      ∃ change outputs, result = .completed change outputs ∧ change.Changed
    terminated := fun occurrence identity => occurrence = true ∧ ∃ change outputs after,
      result = .completed change outputs ∧ after ∈ outputs ∧
      after.current = some { session with active := false } ∧ NoReadmission operation after identity }
  credentials := { committed := fun occurrence identity old new =>
    occurrence = true ∧ identity = request.change.context.identity ∧
    ∃ change outputs, result = .completed change outputs ∧ change.verdict = .changed ∧
      change.before = some old ∧ change.after = some new }
  current := fun occurrence identity => occurrence = true ∧ identity = session.id ∧
    before.current = some session ∧ session.active = true ∧
    ∃ inputs, inventory = some inputs ∧ before ∈ inputs

theorem all_sessions_excludes_1466 (lifecycle inventory request before session) :
    ¬ ImproperSessionInvalidationAfterCredentialChange
      (model lifecycle inventory request before session
        (evaluate .allSessions inventory request) (operate .allSessions)) false true session.id := by
  rintro ⟨⟨_, _, _, _, _, _, ⟨_, _, owner, change, outputs, completed, changed⟩, notTerminated⟩,
    ⟨_, _, current, _, inputs, inventoryEq, present⟩, _⟩
  cases admitted : admit request.moment inventory with
  | error reason => simp [evaluate, admitted] at completed
  | ok sessions =>
    have same : inputs = sessions := Option.some.inj (inventoryEq.symm.trans (admitted_members admitted).1)
    subst inputs
    have actualChange : change = PasswordChangeProtocol.repaired request.change := by
      have actual := completed
      simp only [evaluate, admitted] at actual
      exact (SessionCredentialRuntime.Result.completed.inj actual).1.symm
    subst change
    have verified := every_account_session_revoked request inventory sessions before session
      admitted changed present current owner
    rcases (admitted_members admitted).2 before present with ⟨prior, priorCurrent, ordered, snapshot⟩
    have priorSame := Option.some.inj (priorCurrent.symm.trans current)
    subst prior
    apply notTerminated
    exact ⟨rfl, _, sessions.map (revoke .allSessions request), revoke .allSessions request before,
      verified.1, verified.2.1, revoked_session_inactive request before session current ordered snapshot owner,
      verified.2.2⟩

theorem no_completed_change_excludes_1466 (lifecycle inventory request before session result operation)
    (unchanged : ∀ change outputs, result = .completed change outputs → ¬ change.Changed) :
    ¬ ImproperSessionInvalidationAfterCredentialChange
      (model lifecycle inventory request before session result operation) false true session.id := by
  rintro ⟨⟨_, _, _, _, _, _, ⟨_, _, _, change, outputs, completed, changed⟩, _⟩, _⟩
  exact unchanged change outputs completed changed

end CWE.SessionCredentialInterpretation
