import Vulnology.CWE.InvariantRandomUse

namespace VulnologyTests.Proofs.InvariantRandomUse

theorem case_344_to_330_support_of_the_consumed_law : (
open CWE in ∀ {E V S L : Type} {selection : EnvironmentValueUse E V}
    {scheme : RandomScheme S L} {site : S} {law : L} {use : RandomUse S L}
    (invariant : UseOfInvariantValueInDynamicallyChangingContext selection)
    (applied : scheme.applied site law) (relies : use.relies site) (consumed : use.consumes site law)
    (possible : L → V → Prop)
    (covered : ∀ value, possible law value → ∃ environment, selection.selected environment value)
    (diversity : use.adequate site law → ∃ a b, possible law a ∧ possible law b ∧ a ≠ b), UseOfInsufficientlyRandomValues scheme site use
) :=
@CWE.invariantSelection_excludes_required_output_diversity

theorem case_344_and_330_single_output_under_diversity_requirement : (
open CWE CWE.InvariantRandomUse in UseOfInvariantValueInDynamicallyChangingContext selection ∧ UseOfInsufficientlyRandomValues (RandomScheme.observed (fun x : Bool => x = false)) () (use True)
) :=
open CWE CWE.InvariantRandomUse in by
  refine ⟨selection_is_invariant, ?_⟩
  apply invariantSelection_excludes_required_output_diversity selection_is_invariant (law := fun x : Bool => x = false) rfl trivial trivial (fun law x => law x)
  · intro value selected
    exact ⟨false, selected⟩
  · exact fun adequate => adequate

theorem case_344_fixed_selection_with_independent_two_output_law : (
open CWE CWE.InvariantRandomUse in UseOfInvariantValueInDynamicallyChangingContext selection ∧ ¬ UseOfInsufficientlyRandomValues (RandomScheme.observed (fun _ : Bool => True)) () (use True)
) :=
open CWE CWE.InvariantRandomUse in by
  refine ⟨selection_is_invariant, ?_⟩
  rintro ⟨law, rfl, _, _, inadequate⟩
  exact inadequate ⟨false, true, trivial, trivial, by decide⟩

theorem case_344_setting_used_without_reliance_on_randomness : (
open CWE CWE.InvariantRandomUse in UseOfInvariantValueInDynamicallyChangingContext selection ∧ ¬ UseOfInsufficientlyRandomValues (RandomScheme.observed (fun x : Bool => x = false)) () (use False)
) :=
open CWE CWE.InvariantRandomUse in by
  refine ⟨selection_is_invariant, ?_⟩
  rintro ⟨_, _, relies, _⟩
  exact relies

end VulnologyTests.Proofs.InvariantRandomUse
