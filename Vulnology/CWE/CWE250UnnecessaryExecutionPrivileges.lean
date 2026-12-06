import Vulnology.CWE.PrivilegeExecution

/-! CWE-250, Base. An actual operation uses a strict excess over a minimal
sufficient authority set, creating a new weakness or amplifying a consequence.
The same threat/context is compared under actual and minimal authority. Merely
being privileged, or choosing a different sufficient alternative, is not enough. -/
namespace CWE

abbrev ExecutionWithUnnecessaryPrivileges (m : PrivilegeExecution Event Privilege Threat) (event : Event) : Prop :=
  m.inScope event ∧ m.executed event ∧ ∃ minimum,
    m.MinimalSufficient event minimum ∧ m.StrictExcess event minimum ∧
      ∃ threat, m.risk event minimum threat < m.risk event (m.actual event) threat

theorem minimalActualAuthority_excludes_unnecessaryPrivileges
    {m : PrivilegeExecution Event Privilege Threat} {event}
    (minimal : m.MinimalSufficient event (m.actual event)) :
    ¬ ExecutionWithUnnecessaryPrivileges m event := by
  rintro ⟨_, _, minimum, sufficient, ⟨subset, privilege, actual, unnecessary⟩, _⟩
  exact unnecessary (minimal.2 minimum subset sufficient.1 privilege actual)

end CWE
