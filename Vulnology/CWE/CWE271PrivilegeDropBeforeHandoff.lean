import Vulnology.CWE.PrivilegeReductionBoundary

/-! CWE-271, Class. Required reduction has not happened before control of the
same resource is transferred to an actor lacking the retained privilege. The
privilege must actually be carried into that control, not merely retained in an
unrelated product context. Deliberate permitted delegation is not a failed drop. -/
namespace CWE

abbrev PrivilegeDropBeforeHandoffFailure
    (m : PrivilegedResourceHandoff Event Actor Resource Privilege) (event : Event) : Prop :=
  m.boundary.inScope event ∧ m.boundary.reached event ∧ m.transferred event ∧
    ∃ privilege, m.boundary.Residual event privilege ∧
      ¬ m.recipientAuthority event (m.recipient event) privilege ∧
      m.carried event (m.target event) privilege

theorem noResidualPrivileges_excludes_handoffFailure
    {m : PrivilegedResourceHandoff Event Actor Resource Privilege} {event}
    (reduced : ∀ privilege, ¬ m.boundary.Residual event privilege) :
    ¬ PrivilegeDropBeforeHandoffFailure m event := by
  rintro ⟨_, _, _, privilege, residual, _⟩
  exact reduced privilege residual

end CWE
