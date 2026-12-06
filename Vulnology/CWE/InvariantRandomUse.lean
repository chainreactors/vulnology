import Vulnology.CWE.CWE344InvariantEnvironmentValue
import Vulnology.CWE.RandomScheme

namespace CWE

theorem invariantSelection_excludes_required_output_diversity
    {E V S L : Type} {selection : EnvironmentValueUse E V}
    {scheme : RandomScheme S L} {site : S} {law : L} {use : RandomUse S L}
    (invariant : UseOfInvariantValueInDynamicallyChangingContext selection)
    (applied : scheme.applied site law) (relies : use.relies site) (consumed : use.consumes site law)
    (possible : L → V → Prop)
    (covered : ∀ value, possible law value → ∃ environment, selection.selected environment value)
    (diversity : use.adequate site law → ∃ a b, possible law a ∧ possible law b ∧ a ≠ b) :
    UseOfInsufficientlyRandomValues scheme site use := by
  obtain ⟨fixed, unique, _⟩ := invariant
  refine ⟨law, applied, relies, consumed, ?_⟩
  intro adequate
  obtain ⟨a, b, aPossible, bPossible, distinct⟩ := diversity adequate
  obtain ⟨ea, selectedA⟩ := covered a aPossible
  obtain ⟨eb, selectedB⟩ := covered b bPossible
  exact distinct ((unique ea a selectedA).trans (unique eb b selectedB).symm)

namespace InvariantRandomUse

def selection : EnvironmentValueUse Bool Bool where
  selected := fun _ output => output = false
  mayVary := fun a b => a ≠ b
  shouldVary := fun _ _ => False

theorem selection_is_invariant : UseOfInvariantValueInDynamicallyChangingContext selection :=
  ⟨false, fun _ _ selected => selected, false, true, by decide, rfl, rfl, Or.inl (show false ≠ true from by decide)⟩

def use (reliesOnRandomness : Prop) : RandomUse Unit (Bool → Prop) where
  relies := fun _ => reliesOnRandomness
  consumes := fun _ _ => True
  adequate := fun _ support => ∃ a b, support a ∧ support b ∧ a ≠ b

end InvariantRandomUse
end CWE
