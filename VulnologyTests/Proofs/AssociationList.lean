import Vulnology.CWE.AssociationList

namespace VulnologyTests.Proofs.AssociationList

theorem case_462_independent_entry_positions : (
open CWE in ∀ {K V : Type} (entries : List (K × V)), DuplicateKeyInAssociativeList entries ↔ ∃ i j : Fin entries.length, i < j ∧ (entries.get i).1 = (entries.get j).1
) :=
CWE.duplicate_key_iff_positions

end VulnologyTests.Proofs.AssociationList
