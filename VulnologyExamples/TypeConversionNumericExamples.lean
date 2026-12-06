import Vulnology.CWE.TypeConversionModel
import VulnologyExamples.CalculationExamples
import Vulnology.CWE.TypeConversionNumeric

namespace CWE.TypeConversionNumericExamples

inductive NumericType where
  | unsigned16 | unsigned8
  deriving DecidableEq

abbrev sourceType (_ : Int) : NumericType := .unsigned16
abbrev targetType (_ : Int) : NumericType := .unsigned8
abbrev executes (request source : Int) (fromType toType : NumericType) (result : Int) : Prop :=
  source = request ∧ fromType = .unsigned16 ∧ toType = .unsigned8 ∧
  result = CalculationExamples.unsignedByte.wrap source
abbrev contract (request source : Int) (fromType toType : NumericType) (result : Int) : Prop :=
  source = request ∧ fromType = .unsigned16 ∧ toType = .unsigned8 ∧ result = source

theorem executionBinding (request result : Int) :
    CalculationExamples.narrowing.calculation.produced request result ↔
      executes request request (sourceType request) (targetType request) result :=
  ⟨fun actual => ⟨rfl, rfl, rfl, actual⟩, fun actual => actual.2.2.2⟩
theorem contractBinding (request result : Int) :
    CalculationExamples.narrowing.calculation.correct request result ↔
      contract request request (sourceType request) (targetType request) result :=
  ⟨fun correct => ⟨rfl, rfl, rfl, correct⟩, fun correct => correct.2.2.2⟩

abbrev conversion := CalculationExamples.narrowing.asTypeConversion sourceType targetType
  executes contract executionBinding contractBinding

theorem numeric_leaf_lifts_under_explicit_same_complete_contract :
    IncorrectTypeConversion conversion 256 :=
  incorrectNumericConversion_with_same_contract_implies_incorrectTypeConversion
    sourceType targetType executes contract executionBinding contractBinding
    (by decide) CalculationExamples.truncation_is_conversion_error

theorem lossless_numeric_conversion_is_not_incorrect : ¬ IncorrectTypeConversion conversion 7 := by
  apply correctConversions_exclude_incorrectTypeConversion
  intro result actual
  exact ⟨rfl, rfl, rfl, actual.2.2.2⟩

end CWE.TypeConversionNumericExamples
