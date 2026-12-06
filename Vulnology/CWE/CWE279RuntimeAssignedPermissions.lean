import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.CWE278PreservedInheritedPermissions

/-! CWE-279, Variant. A runtime permission assignment disagrees with an actual
user-specified policy. Both excess and missing permissions are represented.
The user's policy need not coincide with independent security requirements. -/
namespace CWE

abbrev IncorrectExecutionAssignedPermissions
    (m : RuntimePermissions Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧
    m.assignment.phase event = .runtime ∧ m.userSpecified event ∧
      ∃ actor action, ¬ (m.assignment.actual event actor (m.assignment.target event) action ↔ m.userPolicy event actor action)

theorem userPolicyPreserved_excludes_runtimePermissionFailure
    {m : RuntimePermissions Event Actor Resource Action} {event}
    (correct : ∀ actor action,
      m.assignment.actual event actor (m.assignment.target event) action ↔ m.userPolicy event actor action) :
    ¬ IncorrectExecutionAssignedPermissions m event := by
  rintro ⟨_, _, _, _, actor, action, wrong⟩
  exact wrong (correct actor action)

end CWE
