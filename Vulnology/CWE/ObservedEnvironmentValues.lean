import Vulnology.CWE.EnvironmentValueComparison

namespace CWE.EnvironmentValueUse

def ofUses (environment : Site → E) (used : Site → V → Prop) (variation : E → E → Variation) :
    EnvironmentValueUse E V where
  selected env value := ∃ site, environment site = env ∧ used site value
  mayVary a b := variation a b = .permitted
  shouldVary a b := variation a b = .required

theorem invariant_of_uses {environment : Site → E} {used : Site → V → Prop} {variation : E → E → Variation}
    {first second : Site} {value : V} (firstUse : used first value) (secondUse : ∃ v, used second v)
    (uniform : ∀ site actual, used site actual → actual = value)
    (distinct : environment first ≠ environment second)
    (varies : variation (environment first) (environment second) ≠ .stable) :
    UseOfInvariantValueInDynamicallyChangingContext (ofUses environment used variation) := by
  obtain ⟨v, actual⟩ := secondUse
  have secondAtValue : used second value := uniform second v actual ▸ actual
  refine ⟨value, ?_, environment first, environment second, distinct, ⟨first, rfl, firstUse⟩,
    ⟨second, rfl, secondAtValue⟩, ?_⟩
  · rintro _ _ ⟨site, _, observed⟩
    exact uniform site _ observed
  · cases h : variation (environment first) (environment second) with
    | stable => exact False.elim (varies h)
    | permitted => exact Or.inl h
    | required => exact Or.inr h

theorem one_environment_excludes {environment : Site → E} {used : Site → V → Prop} {variation : E → E → Variation}
    {only : E} (single : ∀ site actual, used site actual → environment site = only) :
    ¬ UseOfInvariantValueInDynamicallyChangingContext (ofUses environment used variation) := by
  rintro ⟨_, _, _, _, different, ⟨one, rfl, first⟩, ⟨two, rfl, second⟩, _⟩
  exact different ((single one _ first).trans (single two _ second).symm)

theorem stable_use_excludes (environment : Site → E) (used : Site → V → Prop) :
    ¬ UseOfInvariantValueInDynamicallyChangingContext (ofUses environment used (fun _ _ => .stable)) := by
  rintro ⟨_, _, _, _, _, _, _, permitted | required⟩
  · cases permitted
  · cases required

end CWE.EnvironmentValueUse
