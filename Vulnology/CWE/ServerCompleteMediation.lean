import Vulnology.CWE.CWE638CompleteMediation
import Vulnology.CWE.ClientTrustProtocol

namespace CWE.ServerMediation

open ClientTrustProtocol

structure Call where
  environment : Environment
  request : Request
  before : ClientTrustProtocol.State

/-- The index identifies an invocation. The protected resource is the target's
operation in the server model. A completed use includes the actual state change;
the authorization evaluation is matched to the checks stored with that result. -/
def history {Index : Type} (calls : Index → Call) (variant : Variant) (dispatch : Operation) :
    Mediation Index Index Nat Nat where
  actor i := (calls i).request.context.user
  resource i := (calls i).request.context.target
  requiresCheck i := (calls i).request.purpose = .authorization
  accessed i :=
    let c := calls i
    let output := dispatch (some c.environment) c.request c.before
    ∃ checks event, output.1 = .executed checks event ∧ event.occurrence = c.request.context.occurrence ∧
      event.user = c.request.context.user ∧ event.target = c.request.context.target ∧
      output.2.protectedValue = c.before.protectedValue + 1
  owner := id
  timely i :=
    let c := calls i
    ∃ checks, evaluate variant c.environment c.request = .allow checks ∧
      (dispatch (some c.environment) c.request c.before).1.checks = some checks
  performed i actor resource :=
    let c := calls i
    actor = c.request.context.user ∧ resource = c.request.context.target ∧
      ∃ checks, (dispatch (some c.environment) c.request c.before).1.checks = some checks ∧ checks.security.isSome = true

theorem checked_mediates_every_access {Index : Type} (calls : Index → Call) :
    ¬ NotUsingCompleteMediation (history calls .checked repaired) := by
  apply (completeMediation_iff _).mpr
  rintro i _ ⟨checks, event, executed, _⟩
  have allowed := (execute_executed executed).1
  obtain ⟨_, _, guarded, fields⟩ := evaluate_allow allowed
  have recorded : (repaired (some (calls i).environment) (calls i).request (calls i).before).1.checks = some checks := by
    rw [executed]
    rfl
  have accepted : checks.security = some true := by
    rw [fields]
    rcases guarded with h | ⟨impossible, _⟩
    · exact h
    · cases impossible
  exact ⟨i, rfl, ⟨checks, allowed, recorded⟩, rfl, rfl, checks, recorded, by simp [accepted]⟩

/-- Each occurrence uses its own grants, including when two calls address the same target. -/
theorem accessed_iff_allowed {Index : Type} (calls : Index → Call) (i : Index)
    (matched : Matches (calls i).request.purpose (calls i).request.actual)
    (feasible : (calls i).request.context.attempt.feasible = true)
    (held : CanPresent (calls i).request.context.attempt (calls i).request.context.attempt.request.credential) :
    (history calls .checked repaired).accessed i ↔ Allowed (calls i).environment (calls i).request := by
  constructor
  · rintro ⟨checks, event, executed, _⟩
    exact checked_executed_allowed executed
  · intro allowed
    obtain ⟨checks, event, executed, changed⟩ :=
      checked_available _ _ (calls i).before matched allowed feasible held
    obtain ⟨_, occurrence, user, target, _⟩ := execute_executed executed
    exact ⟨checks, event, executed, occurrence, user, target, changed⟩

end CWE.ServerMediation
