import Vulnology.CWE.OwnershipAssignmentSource

namespace VulnologyTests.Proofs.OwnershipAssignmentSource

theorem case_708_retained_outsider : (
open CWE CWE.OwnershipExamples in let m := { jointOwners with allowed := fun _ _ entity => entity = 0 }; ImproperOwnershipManagement m () ∧ ¬ IncorrectOwnershipAssignment m (fun _ entity => entity = 0) ()
) :=
@CWE.OwnershipSource.retained_outsider_boundary

end VulnologyTests.Proofs.OwnershipAssignmentSource
