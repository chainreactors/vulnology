import VulnologyExamples.TypeConversionExamples

namespace VulnologyTests.Proofs.TypeConversionExamples

theorem type_conversion_independent_complete_object_conversion_is_incorrect : (
CWE.IncorrectTypeConversion
  CWE.TypeConversionExamples.objectConversion 7
) :=
CWE.TypeConversionExamples.independent_complete_object_conversion_is_incorrect

theorem type_conversion_unused_bad_conversion_does_not_supply_sensitive_calculation : (
¬CWE.IncorrectCalculation
    CWE.TypeConversionExamples.objectConversion.calculation 7
) :=
CWE.TypeConversionExamples.unused_bad_conversion_does_not_supply_sensitive_calculation

theorem type_conversion_independently_correct_object_conversion_is_safe : (
∀ (request : Nat),
  ¬CWE.IncorrectTypeConversion CWE.TypeConversionExamples.correctObjectConversion request
) :=
CWE.TypeConversionExamples.independently_correct_object_conversion_is_safe

theorem type_conversion_same_type_bad_operation_is_not_cross_type_conversion : (
¬CWE.IncorrectTypeConversion
    CWE.TypeConversionExamples.sameTypeOperation 7
) :=
CWE.TypeConversionExamples.same_type_bad_operation_is_not_cross_type_conversion

end VulnologyTests.Proofs.TypeConversionExamples
