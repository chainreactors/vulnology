import Vulnology.CWE.NulRepresentationTerminator

namespace VulnologyTests.Proofs.NulRepresentationTerminator

theorem case_626_to_147 : (
open CWE CWE.NulRepresentation in ∀ {I W M C F : Type} {m : Crossing I W M C F} {p : SyntaxBoundaries I W M Nat} {i}, NullByteInteractionError m i → p.elements = m.effects.elements → p.source i = m.source i → (∀ wire outcome pos, m.effects.observes i wire outcome pos → (m.source i)[pos]? = some 0 → (p.parse wire).outcome = outcome ∧ ∃ use ∈ (p.parse wire).boundaries, use.role = .terminator ∧ use.Valid (p.tokens wire).length ∧ p.requiresNeutralization i pos 1 .terminator ∧ p.originates i pos 1 wire use) → InputTerminatorNeutralization p i
) :=
CWE.NulRepresentation.to_147

theorem case_626_no_terminator : (
open CWE CWE.NulRepresentation in ∀ {W M : Type} (p : SyntaxBoundaries Unit W M Nat), (∀ w u, u ∈ (p.parse w).boundaries → u.role ≠ .terminator) → NullByteInteractionError changed.model () ∧ ¬ InputTerminatorNeutralization p ()
) :=
CWE.NulRepresentation.no_terminator

end VulnologyTests.Proofs.NulRepresentationTerminator
