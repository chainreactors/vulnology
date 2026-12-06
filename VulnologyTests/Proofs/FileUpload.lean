import Vulnology.CWE.FileUpload

namespace VulnologyTests.Proofs.FileUpload

theorem case_646_name_reliance : (
open CWE CWE.FileUpload in ∀ p : Pair, p.relies ↔ p.uploaded = true ∧ p.canVary = true ∧ (p.first.isSome && p.second.isSome && p.first != p.second) = true
) :=
CWE.FileUpload.Pair.relies_iff

theorem case_434_approved_type_and_processing : (
open CWE CWE.FileUpload in ∀ a : Assessment, a.possible ↔ a.admitted = true ∧ a.automaticallyProcessed = true ∧ a.dangerous ≠ some false
) :=
CWE.FileUpload.Assessment.possible_iff

end VulnologyTests.Proofs.FileUpload
