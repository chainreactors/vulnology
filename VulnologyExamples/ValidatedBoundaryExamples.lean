import VulnologyExamples.ValidationExamples
import VulnologyExamples.NeutralizationExamples
import Vulnology.CWE.ValidatedBoundary

/-! Validation can support a safe boundary when the checked property suffices
and the actual gate enforces it. Neither premise follows from a correct check. -/
namespace CWE.ValidatedBoundaryExamples

open NeutralizationExamples

abbrev validator : InputValidation (List Nat) where
  site := ValidationExamples.site (fun input => some (decide (0 ∉ input)))
  property := fun input => 0 ∉ input

abbrev filteredFlow : MessageFlow (List Nat) (List Symbol) (List (List Nat)) :=
  { flow raw with produced := fun input wire => wire = raw input ∧ 0 ∉ input }

theorem validator_correct (input : List Nat) : validator.Correct input :=
  Decision.correct_decide _

theorem raw_eq_quoted_without_separator {input : List Nat} (noZero : 0 ∉ input) :
    raw input = quoted input := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    have nonzero : value ≠ 0 := by
      intro zero
      subst value
      exact noZero (by simp)
    have tailNoZero : 0 ∉ rest := fun member => noZero (List.mem_cons_of_mem value member)
    change (if value = 0 then Symbol.separator else Symbol.literal value) :: raw rest =
      Symbol.literal value :: quoted rest
    rw [if_neg nonzero, ih tailNoZero]

theorem filtered_gate (input : List Nat) (wire : List Symbol)
    (produced : filteredFlow.produced input wire) : validator.site.check input = some true :=
  congrArg some (decide_eq_true produced.2)

theorem no_separator_suffices (input : List Nat) (wire : List Symbol)
    (outcome : Option (List (List Nat))) (noZero : validator.property input)
    (produced : filteredFlow.produced input wire) (interpreted : filteredFlow.interpret wire outcome) :
    filteredFlow.SafeResult input outcome := by
  rcases produced with ⟨produced, _⟩
  subst wire
  subst outcome
  change parse (raw input) = [input]
  rw [raw_eq_quoted_without_separator noZero, quoted_preserves_interpretation]

theorem validated_filter_is_safe (input : List Nat) : ¬ ImproperNeutralization filteredFlow input :=
  validatedBoundary_excludes_improperNeutralization validator filteredFlow
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun input _ => validator_correct input)
    filtered_gate no_separator_suffices input

/-- This validator computes a correct denial, but the boundary ignores it. -/
theorem correct_check_without_gate_is_not_safety :
    (∀ input, ¬ ImproperInputValidation validator input) ∧
      ImproperNeutralization (flow raw) [7, 0, 8] :=
  ⟨fun input => correctValidation_excludes_improperInputValidation (validator_correct input),
    unquoted_output_violates_boundary⟩

abbrev lengthValidator : InputValidation (List Nat) where
  site := ValidationExamples.site (fun input => some (decide (input.length ≤ 10)))
  property := fun input => input.length ≤ 10

abbrev lengthBoundedFlow : MessageFlow (List Nat) (List Symbol) (List (List Nat)) :=
  { flow raw with produced := fun input wire => wire = raw input ∧ input.length ≤ 10 }

theorem length_check_correct (input : List Nat) : lengthValidator.Correct input :=
  Decision.correct_decide _

theorem length_gate (input : List Nat) (wire : List Symbol)
    (produced : lengthBoundedFlow.produced input wire) :
    lengthValidator.site.check input = some true :=
  congrArg some (decide_eq_true produced.2)

/-- Correctly checking and enforcing length does not preserve token syntax. -/
theorem enforced_quantity_is_not_sufficient :
    (∀ input, ¬ ImproperInputValidation lengthValidator input) ∧
      (∀ input wire, lengthBoundedFlow.produced input wire →
        lengthValidator.site.check input = some true) ∧
      ImproperNeutralization lengthBoundedFlow [7, 0, 8] :=
  ⟨fun input => correctValidation_excludes_improperInputValidation (length_check_correct input),
    length_gate,
    ⟨trivial, raw [7, 0, 8], some [[7], [8]], ⟨rfl, by decide⟩, rfl,
      by change ¬ ([[7], [8]] : List (List Nat)) = [[7, 0, 8]]; decide⟩⟩

abbrev missingValidation : InputValidation (List Nat) :=
  { validator with site := ValidationExamples.site (fun _ => none) }

theorem safe_encoding_does_not_fill_missing_check :
    (∀ input, ¬ ImproperNeutralization (flow quoted) input) ∧
      ImproperInputValidation missingValidation [7, 0, 8] :=
  ⟨quoted_excludes_neutralization,
    ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩⟩

end CWE.ValidatedBoundaryExamples
