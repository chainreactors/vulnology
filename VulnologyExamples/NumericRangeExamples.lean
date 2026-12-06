import Vulnology.CWE.NumericRangeProtocol

namespace CWE.NumericRangeExamples

open NumericRangeProtocol

abbrev below : Request := ⟨⟨1, 5, by decide⟩, 0⟩
abbrev atMinimum : Request := { below with value := 1 }
abbrev atMaximum : Request := { below with value := 5 }
abbrev above : Request := { below with value := 6 }
abbrev negative : Request := ⟨⟨-5, 5, by decide⟩, -6⟩

theorem maximum_only_missing (request : Request) (upper : request.value ≤ request.range.upper) :
    NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) request := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · exact ⟨⟨true, by simp [NumericRangeValidation.upperValidation, model, maximumOnly, upper],
      by simp [Decision.Agrees, NumericRangeValidation.upperValidation, model, upper]⟩,
      by simp [model, maximumOnly, upper]⟩
  · exact fun ⟨_, absent, _⟩ => Option.noConfusion absent

theorem below_minimum : NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) below :=
  maximum_only_missing below (by decide)

theorem negative_minimum : NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) negative :=
  maximum_only_missing negative (by decide)

theorem safe_value_still_missing : NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) atMinimum :=
  maximum_only_missing atMinimum (by decide)

theorem fake_verdict_not_verification : NumericRangeComparisonWithoutMinimumCheck (model pretendMinimum) below := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · exact ⟨⟨true, rfl, by simp [Decision.Agrees, NumericRangeValidation.upperValidation, model, below]⟩, rfl⟩
  · intro verified
    have impossible := Decision.sound_accepted_implies_property verified rfl
    exact (by decide : ¬ (1 : Int) ≤ 0) impossible

theorem repaired_all (request) : ¬ NumericRangeComparisonWithoutMinimumCheck (model repaired) request := repaired_excludes request
theorem lower_boundary_accepted : (repaired atMinimum).accepted = true := rfl
theorem upper_boundary_accepted : (repaired atMaximum).accepted = true := rfl
theorem below_rejected : (repaired below).accepted = false := rfl
theorem above_short_circuit : repaired above = ⟨some false, none, false⟩ := rfl

theorem short_circuit_not_missing : ¬ NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) above :=
  upperRejected_excludes_missingMinimum rfl

theorem ignored_correct_rejection_not_missing :
    ¬ NumericRangeComparisonWithoutMinimumCheck (model ignoreMinimum) below :=
  minimumVerified_excludes_missingMinimum (Decision.rejected_is_sound _)

theorem ignored_rejection_still_unsafe : (ignoreMinimum below).accepted = true ∧ ¬ below.range.Contains below.value :=
  ⟨rfl, by simp [below, IntegerRange.Contains]⟩

theorem not_required_not_missing : ¬ NumericRangeComparisonWithoutMinimumCheck
    { model maximumOnly with site := { (model maximumOnly).site with mustValidate := fun _ => False } } below := by
  rintro ⟨⟨_, _, impossible⟩, _⟩
  exact impossible

theorem out_of_scope_not_missing : ¬ NumericRangeComparisonWithoutMinimumCheck
    { model maximumOnly with site := { (model maximumOnly).site with inScope := fun _ => False } } below := by
  rintro ⟨⟨impossible, _⟩, _⟩
  exact impossible

theorem not_received_not_missing : ¬ NumericRangeComparisonWithoutMinimumCheck
    { model maximumOnly with site := { (model maximumOnly).site with received := fun _ => False } } below := by
  rintro ⟨⟨_, impossible, _⟩, _⟩
  exact impossible

theorem lower_type_invariant_suffices (maximum value : Nat) :
    ¬ NumericRangeComparisonWithoutMinimumCheck (naturalModel maximum) value := natural_excludes maximum value

theorem invalid_bounds_audited (history) :
    execute repaired ⟨7, 5, 1, 3⟩ history =
      (.error (.reversedBounds 5 1), history ++ [⟨⟨7, 5, 1, 3⟩, .error (.reversedBounds 5 1)⟩]) := rfl

end CWE.NumericRangeExamples
