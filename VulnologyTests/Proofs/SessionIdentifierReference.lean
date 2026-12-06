import Vulnology.CWE.SessionIdentifierReference

namespace VulnologyTests.Proofs.SessionIdentifierReference

theorem case_384_authenticated_user_sphere_to_610 : (
open CWE in ∀ (m : SessionIdentifierBinding Nat Nat Nat Nat Nat Nat Nat Nat) (o l c u : Nat), SessionFixation m o l c u → SessionFixation m o l c u ∧ ExternallyControlledReferenceToAnotherSphere (m.reference (m.ownerSphere c)) u
) :=
fun _ _ _ _ _ bad => CWE.SessionIdentifierBinding.authenticated_sphere bad

theorem case_384_broader_resource_sphere : (
open CWE in ∀ (m : SessionIdentifierBinding Nat Nat Nat Nat Nat Nat Nat Nat) (o l c u : Nat), SessionFixation m o l c u → SessionFixation m o l c u ∧ ¬ ExternallyControlledReferenceToAnotherSphere (m.reference (fun _ _ => True)) u
) :=
fun _ _ _ _ _ bad => CWE.SessionIdentifierBinding.broader_sphere bad

end VulnologyTests.Proofs.SessionIdentifierReference
