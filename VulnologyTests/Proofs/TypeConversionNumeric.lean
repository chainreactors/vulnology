import Vulnology.Mod.TypeConversionNumeric

namespace VulnologyTests.Proofs.TypeConversionNumeric

theorem type_conversion_executionBinding : (
∀ (request result : Int),
  CWE.CalculationExamples.narrowing.calculation.produced request result ↔
    CWE.TypeConversionNumericExamples.executes request request (CWE.TypeConversionNumericExamples.sourceType request)
      (CWE.TypeConversionNumericExamples.targetType request) result
) :=
CWE.TypeConversionNumericExamples.executionBinding

theorem type_conversion_contractBinding : (
∀ (request result : Int),
  CWE.CalculationExamples.narrowing.calculation.correct request result ↔
    CWE.TypeConversionNumericExamples.contract request request (CWE.TypeConversionNumericExamples.sourceType request)
      (CWE.TypeConversionNumericExamples.targetType request) result
) :=
CWE.TypeConversionNumericExamples.contractBinding

theorem type_conversion_numeric_leaf_lifts_under_explicit_same_complete_contract : (
CWE.IncorrectTypeConversion
  CWE.TypeConversionNumericExamples.conversion 256
) :=
CWE.TypeConversionNumericExamples.numeric_leaf_lifts_under_explicit_same_complete_contract

theorem type_conversion_lossless_numeric_conversion_is_not_incorrect : (
¬CWE.IncorrectTypeConversion
    CWE.TypeConversionNumericExamples.conversion 7
) :=
CWE.TypeConversionNumericExamples.lossless_numeric_conversion_is_not_incorrect

theorem case_681_to_704_refinement : (
open CWE in ∀ {Request : Type}
  {Value : Type} {TypeTag : Type} {m : NumericConversion Request Value} {request : Request}
  (sourceType targetType : Request → TypeTag) (executes contract : Request → Value → TypeTag → TypeTag → Value → Prop)
  (executionBinding :
    ∀ (request : Request) (result : Value),
      m.calculation.produced request result ↔
        executes request (m.sourceValue request) (sourceType request) (targetType request) result)
  (contractBinding :
    ∀ (request : Request) (result : Value),
      m.calculation.correct request result ↔
        contract request (m.sourceValue request) (sourceType request) (targetType request) result),
  sourceType request ≠ targetType request →
    IncorrectNumericConversion m request →
      IncorrectTypeConversion
        (m.asTypeConversion sourceType targetType executes contract executionBinding contractBinding) request
) :=
@CWE.incorrectNumericConversion_with_same_contract_implies_incorrectTypeConversion

end VulnologyTests.Proofs.TypeConversionNumeric
