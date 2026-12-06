import Vulnology.CWE.OwnershipModel

namespace VulnologyTests.Proofs.OwnershipModel

theorem case_283_to_282_refinement : (
open CWE in ∀ {Event : Type} {Entity : Type} {Resource : Type}
  {m : CriticalOwnership Event Entity Resource} {event : Event},
  UnverifiedOwnership m event → ImproperOwnershipManagement m.management event
) :=
@CWE.unverifiedOwnership_implies_improperManagement

end VulnologyTests.Proofs.OwnershipModel
