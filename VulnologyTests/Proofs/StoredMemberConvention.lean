import Vulnology.CWE.StoredMemberConvention

namespace VulnologyTests.Proofs.StoredMemberConvention

theorem case_1070_storage_protocol_approved_as_convention : (
open CWE CWE.StoredMembers in ∀ a : Conventions.Assessment Evidence Member Empty, convention ∈ a.approved → a.artifact.meaning → InsufficientAdherenceToConventions a
) :=
CWE.StoredMembers.approved_implies_1076

theorem case_1070_without_adopted_convention : (
open CWE CWE.StoredMembers in ∃ e : Evidence, e.meaning ∧ ¬ InsufficientAdherenceToConventions ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Member Empty))⟩
) :=
CWE.StoredMembers.without_approved_convention

end VulnologyTests.Proofs.StoredMemberConvention
