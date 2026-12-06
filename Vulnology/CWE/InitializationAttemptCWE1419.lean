import Vulnology.CWE.ResourceInitialization
import Vulnology.CWE.InitializationAttempt

/-! CWE-1419, Class, Incomplete. An actual initializer attempt violates its
complete approved initialization contract. Missing an attempt alone, a target
failure which was safely handled, or a report label supplies no witness. -/
namespace CWE

abbrev IncorrectResourceInitialization
    (m : InitializationAttempt Resource Moment Attempt) (attempt : Attempt) : Prop :=
  m.violatesContract attempt ∧ ∃ resource moment,
    m.initialization.history.inScope resource moment ∧ m.attempts attempt resource moment

theorem approvedInitializationAttempts_exclude_incorrectInitialization
    {m : InitializationAttempt Resource Moment Attempt} {attempt}
    (approved : ¬ m.violatesContract attempt) :
    ¬ IncorrectResourceInitialization m attempt := by
  rintro ⟨violation, _⟩
  exact approved violation

end CWE
