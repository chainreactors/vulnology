import Vulnology.CWE.CWE271PrivilegeDropBeforeHandoff

/-! CWE-272, Base. Elevated authority needed by a completed operation is still
held at the first ordinary continuation despite a requirement to restore the
invoking authority. No handoff or exploitation is implied. The official note
warns that not every reasonable opportunity to reduce is itself a vulnerability. -/
namespace CWE

abbrev LeastPrivilegeViolation
    (m : PrivilegedOperationExit Event Operation Privilege) (event : Event) : Prop :=
  m.boundary.inScope event ∧ m.boundary.reached event ∧ m.completed event (m.operation event) ∧
    ∃ privilege, m.boundary.Residual event privilege ∧
      m.requiredForOperation event (m.operation event) privilege ∧ ¬ m.invokingAuthority event privilege

theorem noResidualPrivileges_excludes_operationExitFailure
    {m : PrivilegedOperationExit Event Operation Privilege} {event}
    (reduced : ∀ privilege, ¬ m.boundary.Residual event privilege) :
    ¬ LeastPrivilegeViolation m event := by
  rintro ⟨_, _, _, privilege, residual, _⟩
  exact reduced privilege residual

end CWE
