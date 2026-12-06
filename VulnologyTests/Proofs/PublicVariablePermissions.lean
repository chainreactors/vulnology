import Vulnology.CWE.PublicVariablePermissions

namespace VulnologyTests.Proofs.PublicVariablePermissions

theorem case_493_parent_write_grant : (
open CWE in ∀ (p : CriticalPermissions Nat Nat Nat Nat) event actor write visibility isFinal, CriticalPublicVariableWithoutFinalModifier visibility isFinal (p.critical (p.assignment.target event)) → p.assignment.inScope event → p.assignment.occurred event → p.readOrModify write → (visibility = .publicAccess → isFinal = false → p.assignment.actual event actor (p.assignment.target event) write) → ¬ p.assignment.intended event actor (p.assignment.target event) write → IncorrectCriticalResourcePermissions p event
) :=
CWE.publicVariable_permission_assignment

theorem case_493_no_assignment_event : (
open CWE in ∀ (p : CriticalPermissions Nat Nat Nat Nat) event visibility isFinal, CriticalPublicVariableWithoutFinalModifier visibility isFinal (p.critical (p.assignment.target event)) → ¬ p.assignment.occurred event → ¬ IncorrectCriticalResourcePermissions p event
) :=
fun _ _ _ _ _ absent violation => absent violation.2.1

end VulnologyTests.Proofs.PublicVariablePermissions
