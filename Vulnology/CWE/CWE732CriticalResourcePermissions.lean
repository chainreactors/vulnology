import Vulnology.CWE.PermissionAssignment

/-! CWE-732, Class. A permission specification for a critical target grants
read/modify authority to an unintended actor. Access-time missing authorization
is not substituted for the permission-setting occurrence. No exploit is required. -/
namespace CWE

abbrev IncorrectCriticalResourcePermissions
    (m : CriticalPermissions Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧ m.critical (m.assignment.target event) ∧
    ∃ actor action, m.readOrModify action ∧ m.assignment.UnintendedGrant event actor action

theorem intendedGrants_exclude_criticalPermissionFailure
    {m : CriticalPermissions Event Actor Resource Action} {event}
    (correct : ∀ actor action, m.assignment.actual event actor (m.assignment.target event) action →
      m.assignment.intended event actor (m.assignment.target event) action) :
    ¬ IncorrectCriticalResourcePermissions m event := by
  rintro ⟨_, _, _, actor, action, _, granted, unintended⟩
  exact unintended (correct actor action granted)

end CWE
