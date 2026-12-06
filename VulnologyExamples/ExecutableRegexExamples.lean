import Vulnology.CWE.ExecutableRegex

namespace CWE.ExecutableRegex.Examples

/-- Booleans label abstract pattern modes. No host language is evaluated. -/
def use (embedded insertion available : Bool) : Application Unit Bool Unit Unit Unit where
  matching := RegularExpressionMatching.observed false () (some true) (fun _ => True)
  userControls := fun _ _ => True
  executablePart := fun _ p _ => p = false ∧ embedded = true
  receives := fun _ _ _ => True
  insertModifier := fun _ original _ effective => insertion = true ∧ original = false ∧ effective = true
  executionEnabled := fun _ p => available = true ∧ p = true

private theorem attempted (a b c : Bool) : ∃ result, (use a b c).matching.Performed () result :=
  ⟨some true, trivial, rfl, rfl, rfl⟩

theorem embedded_only : ExecutableRegularExpressionError (use true false false) () :=
  ⟨attempted .., false, (), trivial, Or.inl ⟨rfl, (), ⟨rfl, rfl⟩, trivial⟩⟩

theorem modifier_only : ExecutableRegularExpressionError (use false true true) () :=
  ⟨attempted .., true, (), trivial, Or.inr ⟨false, Or.inl rfl, ⟨rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion h.2, rfl, rfl⟩⟩

theorem ordinary_modifier : ¬ ExecutableRegularExpressionError (use false true false) () := by
  rintro ⟨_, _, _, _, (⟨_, _, part, _⟩ | ⟨_, _, _, _, enabled⟩)⟩
  · exact Bool.noConfusion part.2
  · exact Bool.noConfusion enabled.1

theorem trusted_operand : ¬ ExecutableRegularExpressionError
    ({ use true true true with userControls := fun _ _ => False }) () :=
  fun ⟨_, _, _, controlled, _⟩ => controlled

theorem no_command {Meaning : Type} (c : CommandFlow Unit Bool Meaning) (absent : ∀ p out, ¬ c.interpretCommand (c.language ()) p out) :
    ExecutableRegularExpressionError (use true false false) () ∧ ¬ CommandInjection c () := by
  refine ⟨embedded_only, ?_⟩
  rintro ⟨_, _, _, _, p, out, _, read⟩
  exact absent p out read

end CWE.ExecutableRegex.Examples
