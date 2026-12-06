import Vulnology.CWE.AllocatedResourceReference

namespace VulnologyTests.Proofs.AllocatedResourceReference

theorem case_771_other_reclamation_route : (
∀ {R T H : Type} (m : CWE.ReferenceReclamation R T H) (r : R) (t : T), m.reclaimable r t none → ¬ CWE.MissingReferenceToActiveAllocatedResource m r t
) :=
@CWE.ReferenceReclamation.available_route

theorem case_771_restoration_ineffective : (
∀ {R T H : Type} (m : CWE.ReferenceReclamation R T H) (r : R) (t : T), (∀ (h : H), m.identifies h r → ¬ m.maintained h t → ¬ m.reclaimable r t (some h)) → ¬ CWE.MissingReferenceToActiveAllocatedResource m r t
) :=
@CWE.ReferenceReclamation.restoration_ineffective

end VulnologyTests.Proofs.AllocatedResourceReference
