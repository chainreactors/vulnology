import Vulnology.CWE.RegularExpressionLanguage

namespace VulnologyTests.Proofs.RegularExpressionLanguage

theorem case_186_language_containment : (
open CWE CWE.RegularExpressionLanguage in ∀ {P I : Type} (p : P) (accepts : P → I → Bool) (intended : I → Prop), Misses p accepts intended ↔ ¬ ∀ i, intended i → accepts p i = true
) :=
by intro P I; exact CWE.RegularExpressionLanguage.misses_iff_not_contained

theorem case_186_one_faithful_miss : (
open CWE CWE.RegularExpressionLanguage in ∀ {P I : Type} {p : P} {i : I} {observed : Option Bool} {intended : I → Prop} {accepts : P → I → Bool}, observed = some (accepts p i) → OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed p i observed intended) () → Misses p accepts intended
) :=
by intro P I p i observed intended accepts; exact CWE.RegularExpressionLanguage.of_observed

theorem case_186_complete_intended_inputs : (
open CWE CWE.RegularExpressionLanguage in ∀ {P I : Type} {p : P} {accepts : P → I → Bool} {intended : I → Prop} (observed : I → Option Bool), (∀ i b, observed i = some b → accepts p i = b) → (∀ i, intended i → ∃ b, observed i = some b) → (Misses p accepts intended ↔ ∃ i, OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed p i (observed i) intended) ())
) :=
by intro P I p accepts intended; exact CWE.RegularExpressionLanguage.misses_iff_observed

theorem case_186_incomplete_sample : (
open CWE CWE.RegularExpressionLanguage in let observed := fun i : Bool => if i then some true else none; Misses () (fun _ i => i) (fun _ => True) ∧ ¬ ∃ i, OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed () i (observed i) (fun _ => True)) ()
) :=
open CWE CWE.RegularExpressionLanguage in incomplete_sample

end VulnologyTests.Proofs.RegularExpressionLanguage
