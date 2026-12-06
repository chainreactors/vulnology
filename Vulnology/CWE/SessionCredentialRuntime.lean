import Vulnology.CWE.SessionProtocol
import Vulnology.CWE.PasswordChangeProtocol
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime

/-! Compose the existing verified password change and server session handler.
The host supplies a complete approved inventory of logical session states.
Unknown inventory, duplicate handles and invalid clocks are explicit failures
before any credential change. Successful password change revokes every session
of that stable account, including sessions other than the initiating one.
The inventory and credential context are source-bound approved inputs.
No credential or session payload is copied into audit summaries. -/
namespace CWE.SessionCredentialRuntime

open SessionProtocol

structure Request where
  occurrence : Nat
  moment : Nat
  initiator : Nat
  change : PasswordChangeProtocol.Request
  deriving DecidableEq

inductive Failure where
  | unknownInventory | missingSession | duplicateSession | clockRegression | invalidSnapshot
  deriving DecidableEq

inductive Mode where
  | allSessions | initiatingOnly | leaveSessions | inactiveFlagOnly
  deriving DecidableEq

def operate : Mode → SessionProtocol.State → Action → SessionProtocol.State
  | .inactiveFlagOnly => ignoreActive
  | .allSessions | .initiatingOnly | .leaveSessions => handle

def validate (moment : Nat) (seen : List Nat) : List SessionProtocol.State → Except Failure Unit
  | [] => .ok ()
  | state :: rest => match state.current with
    | none => .error .missingSession
    | some session =>
      if session.id ∈ seen then .error .duplicateSession
      else if moment < state.clock then .error .clockRegression
      else if ¬ (session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock) then
        .error .invalidSnapshot
      else validate moment (session.id :: seen) rest

def admit (moment : Nat) (inventory : Option (List SessionProtocol.State)) : Except Failure (List SessionProtocol.State) := do
  let sessions ← CheckedInput.require .unknownInventory inventory
  validate moment [] sessions
  pure sessions

def revoke (mode : Mode) (request : Request) (state : SessionProtocol.State) : SessionProtocol.State :=
  match state.current with
  | none => record state request.initiator request.moment (.error .unknownSession)
  | some session =>
    if session.identity = request.change.context.identity ∧
        (mode ≠ .leaveSessions ∧ (mode ≠ .initiatingOnly ∨ session.id = request.initiator)) then
      handle state ⟨session.id, request.moment, .revoke⟩
    else state

inductive Result where
  | rejected (reason : Failure) (inventory : Option (List SessionProtocol.State))
  | completed (change : PasswordOperationProtocol.ChangeResult) (sessions : List SessionProtocol.State)
  deriving DecidableEq

def evaluate (mode : Mode) (inventory : Option (List SessionProtocol.State)) (request : Request) : Result :=
  match admit request.moment inventory with
  | .error reason => .rejected reason inventory
  | .ok sessions =>
    let change := PasswordChangeProtocol.repaired request.change
    .completed change (if change.Changed then sessions.map (revoke mode request) else sessions)

inductive Summary where
  | rejected (reason : Failure)
  | completed (verdict : PasswordOperationProtocol.Verdict)
  deriving DecidableEq

def summarize : Result → Summary
  | .rejected reason _ => .rejected reason
  | .completed change _ => .completed change.verdict

def execute (mode : Mode) (inventory : Option (List SessionProtocol.State)) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) : Result × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate mode inventory request) history

theorem audit_preserves_history (mode inventory request history) :
    (execute mode inventory request history).2 =
      history ++ [⟨request.occurrence, summarize (evaluate mode inventory request)⟩] := rfl

end CWE.SessionCredentialRuntime
