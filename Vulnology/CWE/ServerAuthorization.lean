import Vulnology.CWE.AuthorizationObservation
import Vulnology.CWE.ClientTrustProtocol

namespace CWE.ServerAuthorization

open ClientTrustProtocol

inductive Error where
  | execution (reason : Failure)
  | serverNotReached | otherPurpose | missingConfiguration
  deriving DecidableEq

private def record (available : Option Environment) (request : Request) (checks : Checks) (delivered : Bool) :
    Except Error (Authorization.Observation request.context) := do
  if !checks.serverReached then throw .serverNotReached
  if request.purpose != .authorization then throw .otherPurpose
  let some env := available | throw .missingConfiguration
  return ⟨decide (Granted env request.context), checks.security, delivered⟩

/-- A server denial can carry the actual check decision. Execution errors
preserve the original cause, including when the available environment is unknown. -/
def read (available : Option Environment) (request : Request) : Result request → Except Error (Authorization.Observation request.context)
  | .error reason => .error (.execution reason)
  | .denied checks _ => record available request checks false
  | .executed checks _ => record available request checks true

private theorem record_exact {env request checks delivered o}
    (seen : record (some env) request checks delivered = .ok o)
    (bound : checks.security = securityCheck .checked env request) :
    o.configured = decide (Granted env request.context) ∧ o.check = some o.configured := by
  cases reached : checks.serverReached <;> by_cases purpose : request.purpose = .authorization <;>
    simp [record, reached, purpose, bind, Except.bind, pure, Except.pure] at seen
  subst o
  exact ⟨rfl, by simp [bound, securityCheck, PolicyAllowed, purpose]⟩

/-- This property holds for every recorded authorization outcome of the checked
implementation, including denials. Receipt of a protected effect is unnecessary. -/
theorem checked_exact {env request state o}
    (seen : read (some env) request (repaired (some env) request state).1 = .ok o) :
    o.configured = decide (Granted env request.context) ∧ o.check = some o.configured := by
  change read (some env) request (finish request state (evaluate .checked env request)).1 = .ok o at seen
  unfold evaluate at seen
  dsimp only at seen
  repeat' split at seen
  all_goals simp only [finish, read, reduceCtorEq] at seen
  all_goals first | contradiction | exact record_exact seen rfl

theorem checked_classification (p : Authorization.Policy ClientTrustProtocol.Context)
    {env request state o} (seen : read (some env) request (repaired (some env) request state).1 = .ok o) :
    ¬ MissingAuthorization (o.model p) () ∧
      (IncorrectAuthorization (o.model p) () ↔ p.required request.context ∧
        ¬ (Granted env request.context ↔ p.entitled request.context)) ∧
      (ImproperAuthorization (o.model p) () ↔ IncorrectAuthorization (o.model p) ()) := by
  obtain ⟨configured, checked⟩ := checked_exact seen
  simpa only [configured, decide_eq_true_iff] using o.performed_iff p checked

theorem checked_authorized_observation (env request state) (purpose : request.purpose = .authorization)
    (matched : Matches request.purpose request.actual) (allowed : Allowed env request)
    (feasible : request.context.attempt.feasible = true)
    (held : CanPresent request.context.attempt request.context.attempt.request.credential) :
    read (some env) request (repaired (some env) request state).1 = .ok ⟨true, some true, true⟩ := by
  obtain ⟨checks, effect, executed, _⟩ := checked_available env request state matched allowed feasible held
  have fields := (evaluate_allow (execute_executed executed).1).2.2.2
  have granted : Granted env request.context := by simpa [PolicyAllowed, purpose] using allowed.2.2
  rw [executed, fields]
  simp [read, record, purpose, securityCheck, PolicyAllowed, granted, bind, Except.bind, pure, Except.pure]

end CWE.ServerAuthorization
