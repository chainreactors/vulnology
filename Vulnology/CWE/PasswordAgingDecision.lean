import Vulnology.CWE.PasswordAgingProtocol

/-! Interpret the effective first due day through the existing password-aging protocol.
The same request binds both the policy observation and its optional review limit. -/
namespace CWE.PasswordAgingDecision

open PasswordAgingProtocol

inductive Rule where | missing | long

structure Policy where
  request : Request
  firstDue : Option Nat
  maximum : Option Nat

def Policy.model (p : Policy) :=
  modelWithCriterion p.request .password p.firstDue.isSome p.firstDue
    (fun day => ∃ bound, p.maximum = some bound ∧ bound < day)

def Rule.meaning (q : Rule) (p : Policy) : Prop := match q with
  | .missing => NotUsingPasswordAging p.model p.request.snapshot
  | .long => LongPasswordAgingExpiration p.model p.request.snapshot

private def Policy.environment (p : Policy) : Environment where
  observations := some [(p.request.key, ⟨some .password, some p.firstDue.isSome,
    some (p.firstDue.elim .absent PeriodObservation.finite)⟩)]
  criteria := some (p.maximum.toList.map fun bound => (p.request.key, ⟨bound⟩))
  relevance := none

def Policy.evaluate (p : Policy) (q : Rule) : Except Failure Bool :=
  run (match q with | .missing => .missing | .long => .long) p.environment p.request

theorem evaluated_iff (q : Rule) (p : Policy) (answer : Bool)
    (observed : p.evaluate q = .ok answer) : answer = true ↔ q.meaning p := by
  rcases p with ⟨request, period, limit⟩
  cases q <;> cases period <;> cases limit <;>
    simp [Policy.evaluate, Policy.environment, run, missing, long, observe, criterion, readBinding,
      CheckedInput.require, CheckedInput.lookupUnique, Option.elim, bind, Except.bind, pure, Except.pure,
      Rule.meaning, Policy.model, NotUsingPasswordAging, LongPasswordAgingExpiration,
      PasswordAging.PasswordContext, modelWithCriterion] at observed ⊢ <;> simp [← observed]

end CWE.PasswordAgingDecision
