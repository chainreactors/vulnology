import Vulnology.CWE.AuthenticationAttemptProtocol
import Vulnology.CWE.LockoutModel

/-! CWE-645, Base, Incomplete. Easily induced SAME-account lockout prevents an
otherwise usable, validly authenticated legitimate user from accessing the
account. A reasonable approved policy avoids this loss under the SAME attack.
The locked threshold is computed from actual failures, not a lockout flag. -/
namespace CWE

abbrev OverlyRestrictiveAccountLockout (m : AccountLockout Request Payload Actor) : Prop :=
  ∃ attacker victim trace actualFinal repairedFinal,
    m.inScope victim ∧ m.required victim ∧
    m.legitimate (m.actor victim) (m.attempt victim).key ∧
    ¬ m.legitimate attacker (m.attempt victim).key ∧
    m.authentic victim ∧ m.canSubmit (m.actor victim) victim ∧
    m.Attack attacker (m.attempt victim).key trace ∧
    ¬ m.acceptable m.actual ∧ m.acceptable m.repair ∧
    m.Outcome m.actual m.initial victim .succeeded ∧
    TransitionSystem.Runs (m.Step m.actual) m.initial trace actualFinal ∧
    TransitionSystem.Runs (m.Step m.repair) m.initial trace repairedFinal ∧
    m.actual.budget ≤ AuthenticationAttemptProtocol.count m.actual actualFinal.events
      (m.attempt victim).key (m.attempt victim).moment ∧
    m.Outcome m.actual actualFinal victim .blocked ∧
    m.Outcome m.repair repairedFinal victim .succeeded

theorem acceptablePolicy_excludes_overlyRestrictiveAccountLockout
    {m : AccountLockout Request Payload Actor} (acceptable : m.acceptable m.actual) :
    ¬ OverlyRestrictiveAccountLockout m := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, unacceptable, _⟩
  exact unacceptable acceptable

theorem legitimateAvailability_excludes_overlyRestrictiveAccountLockout
    {m : AccountLockout Request Payload Actor}
    (available : ∀ attacker victim trace final,
      m.authentic victim → m.Attack attacker (m.attempt victim).key trace →
      TransitionSystem.Runs (m.Step m.actual) m.initial trace final →
      ¬ m.Outcome m.actual final victim .blocked) :
    ¬ OverlyRestrictiveAccountLockout m := by
  rintro ⟨attacker, victim, trace, final, _, _, _, _, _, authentic, _, attack,
    _, _, _, executed, _, _, blocked, _⟩
  exact available attacker victim trace final authentic attack executed blocked

end CWE
