import Vulnology.CWE.HomoglyphDisplay

namespace VulnologyTests.Proofs.HomoglyphDisplay

theorem case_1007_effective_cue : (
open CWE in ∀ {O G M : Type} {m : HomoglyphDisplay O G M} {o a b}, m.distinguishesEasily o a b → ¬ InsufficientVisualDistinctionOfHomoglyphs m o a b
) :=
by intro O G M m o a b h; exact CWE.HomoglyphDisplay.effective_cue h

theorem case_1007_no_plausible_misreading : (
open CWE in ∀ {O G M : Type} {m : HomoglyphDisplay O G M} {o a b}, (¬ m.mayReadAs o a b) → ¬ InsufficientVisualDistinctionOfHomoglyphs m o a b
) :=
by intro O G M m o a b h; exact CWE.HomoglyphDisplay.no_confusion h

theorem case_1007_possible_unintended_selection : (
open CWE in ∀ {O G M A : Type} {m : HomoglyphDisplay O G M} {o a b} (choose : M → A) (allowed : A → Prop), InsufficientVisualDistinctionOfHomoglyphs m o a b → allowed (choose (m.denotes o a)) → ¬ allowed (choose (m.denotes o b)) → ∃ g, m.mayReadAs o a g ∧ choose (m.denotes o g) ≠ choose (m.denotes o a) ∧ ¬ allowed (choose (m.denotes o g))
) :=
by intro O G M A m o a b choose allowed weak good bad; exact CWE.HomoglyphDisplay.possible_unintended_selection choose allowed weak good bad

theorem case_1007_possible_missed_record : (
open CWE in ∀ {O G M : Type} {m : HomoglyphDisplay O G M} {o a b} (requiresReview : M → Prop), InsufficientVisualDistinctionOfHomoglyphs m o a b → requiresReview (m.denotes o a) → ¬ requiresReview (m.denotes o b) → requiresReview (m.denotes o a) ∧ ∃ g, m.mayReadAs o a g ∧ ¬ requiresReview (m.denotes o g)
) :=
by intro O G M m o a b review weak actual familiar; exact CWE.HomoglyphDisplay.possible_missed_record review weak actual familiar

end VulnologyTests.Proofs.HomoglyphDisplay
