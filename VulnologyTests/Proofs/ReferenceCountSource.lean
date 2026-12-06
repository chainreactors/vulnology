import Vulnology.CWE.ReferenceCountSource

namespace VulnologyTests.Proofs.ReferenceCountSource

theorem reference_count_bound_approval_iff : (
open CWE.ReferenceCountSource in ∀ (approval : Approval) (occurrence : Nat), approval.format = "witness-reference-count-approval/2" → (approval.checkOccurrence occurrence = .ok () ↔ approval.occurrence = some occurrence)
) :=
CWE.ReferenceCountSource.Approval.boundOccurrence_iff

end VulnologyTests.Proofs.ReferenceCountSource
