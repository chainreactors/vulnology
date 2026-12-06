import Vulnology.CWE.PublicNonfinalVariable
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE

/-- Interpret a public, reassignable variable as the target of a permission
assignment. The caller supplies the event and the actor whose write grant
violates policy for this same target. -/
theorem publicVariable_permission_assignment
    (p : CriticalPermissions Event Actor Resource Action) (event : Event) (actor : Actor) (write : Action)
    (visibility : Encapsulation.Visibility) (isFinal : Bool)
    (bad : CriticalPublicVariableWithoutFinalModifier visibility isFinal (p.critical (p.assignment.target event)))
    (scope : p.assignment.inScope event) (occurred : p.assignment.occurred event)
    (mode : p.readOrModify write)
    (grantsWrite : visibility = .publicAccess → isFinal = false →
      p.assignment.actual event actor (p.assignment.target event) write)
    (forbidden : ¬ p.assignment.intended event actor (p.assignment.target event) write) :
    IncorrectCriticalResourcePermissions p event :=
  ⟨scope, occurred, bad.1, actor, write, mode, grantsWrite bad.2.1 bad.2.2, forbidden⟩

end CWE
