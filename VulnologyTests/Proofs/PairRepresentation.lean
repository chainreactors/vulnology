import Vulnology.CWE.PairRepresentation

namespace VulnologyTests.Proofs.PairRepresentation

theorem case_1093_all_write_sequences : (
open CWE in open PairRepresentation in ∀ a b, Equivalent a b ↔ (a = .shared ↔ b = .shared)
) :=
CWE.PairRepresentation.equivalent_iff

theorem case_1093_alias_visible_on_write : (
open CWE in open PairRepresentation in Layout.flat.readAfter ⟨false,false⟩ [⟨true,true⟩] ≠ Layout.shared.readAfter ⟨false,false⟩ [⟨true,true⟩]
) :=
by decide

theorem case_1093_candidate_comparison : (
open CWE in open PairRepresentation in ∀ s : Study, s.violation ↔ ∃ a ∈ s.alternatives, Equivalent s.current a ∧ a.containers < s.current.containers
) :=
CWE.PairRepresentation.Study.violation_iff

end VulnologyTests.Proofs.PairRepresentation
