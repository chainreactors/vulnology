import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.CWE279RuntimeAssignedPermissions

/-! CWE-281, Base. During copy/restore/share, actual target permissions do not
preserve the required source permissions under an approved actor mapping.
Mapped principals may legitimately differ; preserving an insecure source can
still be faithful, while dropping requested permissions can be incorrect. -/
namespace CWE

abbrev ImproperPermissionPreservation
    (m : PermissionPreservation Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧ m.required event ∧
    ∃ actor action, ¬ (m.assignment.actual event actor (m.assignment.target event) action ↔ m.Expected event actor action)

theorem mappedPermissionsPreserved_excludes_preservationFailure
    {m : PermissionPreservation Event Actor Resource Action} {event}
    (correct : ∀ actor action,
      m.assignment.actual event actor (m.assignment.target event) action ↔ m.Expected event actor action) :
    ¬ ImproperPermissionPreservation m event := by
  rintro ⟨_, _, _, actor, action, wrong⟩
  exact wrong (correct actor action)

end CWE
