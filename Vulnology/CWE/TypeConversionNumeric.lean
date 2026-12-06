import Vulnology.CWE.TypeConversionModel
import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow
import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE193OffByOne

/-! Optional bridge to the existing numeric conversion family. The generic
Class and typed-resource models do not import numeric fixtures. -/
namespace CWE

/-- Numeric promotion is explicit: both execution and the full approved
conversion contract must describe the existing numeric occurrence/result.
Source/target tags are independently supplied; bit counts alone are not types. -/
def NumericConversion.asTypeConversion (m : NumericConversion Request Value)
    (sourceType targetType : Request → TypeTag)
    (executes contract : Request → Value → TypeTag → TypeTag → Value → Prop)
    (_executionBinding : ∀ request result, m.calculation.produced request result ↔
      executes request (m.sourceValue request) (sourceType request) (targetType request) result)
    (_contractBinding : ∀ request result, m.calculation.correct request result ↔
      contract request (m.sourceValue request) (sourceType request) (targetType request) result) :
    TypeConversion Request Value Value TypeTag where
  inScope := m.calculation.inScope
  source := m.sourceValue
  sourceType := sourceType
  targetType := targetType
  executes := executes
  contract := contract
  consumed := m.calculation.consumed


theorem incorrectNumericConversion_with_same_contract_implies_incorrectTypeConversion
    {m : NumericConversion Request Value} {request}
    (sourceType targetType : Request → TypeTag)
    (executes contract : Request → Value → TypeTag → TypeTag → Value → Prop)
    (executionBinding : ∀ request result, m.calculation.produced request result ↔
      executes request (m.sourceValue request) (sourceType request) (targetType request) result)
    (contractBinding : ∀ request result, m.calculation.correct request result ↔
      contract request (m.sourceValue request) (sourceType request) (targetType request) result)
    (different : sourceType request ≠ targetType request)
    (wrong : IncorrectNumericConversion m request) :
    IncorrectTypeConversion
      (m.asTypeConversion sourceType targetType executes contract executionBinding contractBinding) request := by
  rcases wrong with ⟨scope, result, actual, incorrect⟩
  exact ⟨scope, different, result, (executionBinding request result).mp actual,
    fun accepted => incorrect ((contractBinding request result).mpr accepted)⟩


end CWE
