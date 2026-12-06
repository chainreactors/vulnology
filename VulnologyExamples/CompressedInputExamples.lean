import Vulnology.CWE.CompressedInputParent

namespace CWE.CompressedInputExamples

inductive Disposition where | silent | rejected
  deriving DecidableEq

/-- An intake silently discards one valid representation. Its review requires
an explicit rejection when the denoted output is oversized. -/
def intake (size : ExpansionSize) : CompressedIntake Unit Disposition where
  denotes _ s := s = size
  handling _ o := o = .silent
  conforms _ _ o := o = .rejected

theorem thresholds (s : ExpansionSize) (multiple ceiling : Nat) :
    ImproperHandlingOfHighlyCompressedData (intake s) (.whole multiple ceiling) ↔
      0 < s.encoded ∧ multiple * s.encoded < s.decoded ∧ ceiling < s.decoded := by
  constructor
  · rintro ⟨_,_,_,rfl,⟨nonempty,ratio⟩,large,_,_⟩
    exact ⟨nonempty,ratio,large⟩
  · rintro ⟨nonempty,ratio,large⟩
    exact ⟨(),s,.silent,rfl,⟨nonempty,ratio⟩,large,rfl,by intro h; cases h⟩

theorem independent_limits :
    ¬ ImproperHandlingOfHighlyCompressedData (intake ⟨2,8⟩) (.whole 3 8) ∧
    ¬ ImproperHandlingOfHighlyCompressedData (intake ⟨4,12⟩) (.whole 3 8) := by
  simp only [thresholds]
  decide

/-- No output was published from the mishandled representation. -/
theorem silent_with_zero_output :
    ImproperHandlingOfHighlyCompressedData (intake ⟨2,12⟩) (.whole 3 8) ∧
    ¬ AsymmetricResourceConsumption
      (ResourceExchange.metered ((), Disposition.silent) ⟨(), .produced, 0⟩ 0 0 True False) := by
  rw [thresholds, ResourceExchange.metered_iff]
  decide

end CWE.CompressedInputExamples
