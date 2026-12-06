import Vulnology.CWE.TypedComparisonProtocol

namespace CWE.TypedComparisonExamples

open TypedComparisonProtocol

def textInteger : Request := ⟨17, .text "42", .integer 42, true⟩
def crossNumeric : Request := ⟨18, .natural 42, .integer 42, true⟩
def sameText : Request := ⟨19, .text "42", .text "42", true⟩
def badText : Request := ⟨20, .text "unknown", .integer 42, true⟩
def booleanInteger : Request := ⟨21, .boolean true, .integer 1, true⟩

theorem actual_text_integer : ComparisonOfIncompatibleTypes
    (model .direct textInteger (primitive textInteger.left textInteger.right) rfl) () :=
  direct_defect _ (by decide) (by decide)

theorem nonsecurity_still_1024 : ComparisonOfIncompatibleTypes
    (model .direct { textInteger with securityRelevant := false }
      (primitive textInteger.left textInteger.right) rfl) () :=
  direct_defect _ (by decide) (by decide)

theorem cross_numeric_safe : ¬ ComparisonOfIncompatibleTypes
    (model .direct crossNumeric (primitive crossNumeric.left crossNumeric.right) rfl) () :=
  compatibleActualTypes_excludes_1024 (by change Compatible .natural .integer; decide)

theorem same_text_safe : ¬ ComparisonOfIncompatibleTypes
    (model .direct sameText (primitive sameText.left sameText.right) rfl) () :=
  equalActualTypes_excludes_1024 rfl

theorem normalization_changes_actual_operands :
    run .normalizeIntegers textInteger =
      .compared (primitive (.integer 42) (.integer 42)) := by decide

theorem unknown_left_is_audited (operation history) :
    execute operation ⟨29, none, some (.integer 42), true⟩ history =
      (.error .missingLeft, history ++ [⟨29, .rejected .missingLeft⟩]) := rfl

theorem unknown_right_is_audited (operation history) :
    execute operation ⟨30, some (.text "42"), none, true⟩ history =
      (.error .missingRight, history ++ [⟨30, .rejected .missingRight⟩]) := rfl

/-- This availability contract rules out both reject-all and constant-return
implementations, while retaining valid compatible cross-type comparisons. -/
def Supported (program : Program) : Prop :=
  run program crossNumeric = .compared (primitive crossNumeric.left crossNumeric.right) ∧
  run program sameText = .compared (primitive sameText.left sameText.right) ∧
  run program textInteger = .error .incompatibleTypes

theorem checked_supported : Supported .checked := by unfold Supported; decide

theorem checked_result {request execution}
    (actual : run .checked request = .compared execution) :
    execution = primitive request.left request.right := by
  simp only [run] at actual
  split at actual
  · exact Result.compared.inj actual |>.symm
  · contradiction

theorem checked_has_result (request : Request)
    (compatible : Compatible request.left.typeOf request.right.typeOf) :
    run .checked request = .compared (primitive request.left request.right) := by
  simp only [run, if_pos compatible]

end CWE.TypedComparisonExamples
