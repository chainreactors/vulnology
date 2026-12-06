import Vulnology.CWE.IntegerRange
import Vulnology.CWE.ValidationSite
import Vulnology.CWE.NumericRangeValidation

/-! CWE-839, Base. After successful maximum verification, required validation
does not establish the minimum. A missing lower verdict and a false lower
acceptance are distinguished by Decision's shared decomposition. Correct
upper-first short-circuit rejection is not a missing-minimum defect. -/
namespace CWE

abbrev NumericRangeComparisonWithoutMinimumCheck (m : NumericRangeValidation Input) (input : Input) : Prop :=
  m.lowerValidation.Applies input ∧ m.MaximumVerified input ∧ ¬ m.MinimumVerified input

theorem minimumVerified_excludes_missingMinimum
    {m : NumericRangeValidation Input} {input} (verified : m.MinimumVerified input) :
    ¬ NumericRangeComparisonWithoutMinimumCheck m input := fun weakness => weakness.2.2 verified

theorem upperRejected_excludes_missingMinimum
    {m : NumericRangeValidation Input} {input} (rejected : m.upperCheck input = some false) :
    ¬ NumericRangeComparisonWithoutMinimumCheck m input := by
  rintro ⟨_, ⟨_, accepted⟩, _⟩
  rw [rejected] at accepted
  cases accepted

theorem missingMinimum_iff_absent_or_falseAcceptance (m : NumericRangeValidation Input) (input : Input) :
    NumericRangeComparisonWithoutMinimumCheck m input ↔
      m.lowerValidation.Applies input ∧ m.MaximumVerified input ∧
        (m.lowerCheck input = none ∨
          (m.lowerCheck input = some true ∧ ¬ (m.range input).lower ≤ m.value input)) := by
  exact and_congr_right fun _ => and_congr_right fun _ =>
    Decision.unsound_iff_absent_or_false_acceptance _ _

end CWE
