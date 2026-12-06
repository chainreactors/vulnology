import Vulnology.CWE.TemporalSymbolicReference

namespace VulnologyTests.Proofs.TemporalSymbolicReference

theorem case_386_outside_later_use : (
open CWE in ∀ {E N R : Type} {m : TemporalSymbolicReference E N R} {e : E}, SymbolicNameNotMappingToCorrectObject m e → (∀ n a later b, m.continues e n a later b → a ≠ b → m.reference.inScope later ∧ m.reference.supplied later n ∧ m.reference.uses later n b ∧ ¬ m.reference.intended later b) → ∃ later, IncorrectlyResolvedReference m.reference later
) :=
CWE.symbolic_change_with_outside_use

end VulnologyTests.Proofs.TemporalSymbolicReference
