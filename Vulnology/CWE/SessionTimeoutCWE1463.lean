import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.SessionManagementCWE1462

namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment : Type}

/-- CWE-1463, Base, Incomplete. An actually authenticated session has no
required timeout or a value exceeding its independently acceptable maximum.
This configuration defect does not require an observed late use. -/
abbrev InsufficientSessionTimeout
    (m : SessionTimeoutConfiguration Occurrence Session Identity Evidence Actor Moment)
    (creation : Occurrence) (session : Session) : Prop :=
  ∃ identity kind,
    m.lifecycle.AuthenticatedSession creation session identity ∧ m.inScope creation session ∧
    m.required creation session kind ∧
    (m.configured creation session kind = none ∨ ∃ value,
      m.configured creation session kind = some value ∧ m.maximum creation session kind < value)

theorem boundedConfiguredTimeouts_exclude_insufficientSessionTimeout
    {m : SessionTimeoutConfiguration Occurrence Session Identity Evidence Actor Moment} {creation session}
    (bounded : ∀ kind, m.required creation session kind → ∃ value,
      m.configured creation session kind = some value ∧ value ≤ m.maximum creation session kind) :
    ¬ InsufficientSessionTimeout m creation session := by
  rintro ⟨_, kind, _, _, required, absent | ⟨value, configured, excessive⟩⟩
  · rcases bounded kind required with ⟨_, configured, _⟩
    rw [absent] at configured
    cases configured
  · rcases bounded kind required with ⟨actual, recorded, acceptable⟩
    have same : value = actual := Option.some.inj (configured.symm.trans recorded)
    subst actual
    exact Nat.not_lt_of_ge acceptable excessive

end CWE
