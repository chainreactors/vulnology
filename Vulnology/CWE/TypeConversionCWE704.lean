import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.TypeConversion

/-! CWE-704, Class, Incomplete. An actual cross-type conversion violates its
complete approved conversion contract. No particular leaf, exploit, later
sensitive use, numeric narrowing or memory-corruption consequence is required. -/
namespace CWE

abbrev IncorrectTypeConversion (m : TypeConversion Request Source Result TypeTag) (request : Request) : Prop :=
  m.inScope request ∧ m.sourceType request ≠ m.targetType request ∧ ∃ result,
    m.calculation.produced request result ∧ ¬ m.calculation.correct request result

theorem correctConversions_exclude_incorrectTypeConversion
    {m : TypeConversion Request Source Result TypeTag} {request}
    (correct : ∀ result, m.calculation.produced request result → m.calculation.correct request result) :
    ¬ IncorrectTypeConversion m request := by
  rintro ⟨_, _, result, actual, wrong⟩
  exact wrong (correct result actual)


theorem incorrectTypeConversion_with_sensitive_use_implies_incorrectCalculation
    {m : TypeConversion Request Source Result TypeTag} {request}
    (wrong : IncorrectTypeConversion m request)
    (used : ∀ result, m.calculation.produced request result → ∃ use, m.consumed request result use) :
    IncorrectCalculation m.calculation request := by
  rcases wrong with ⟨scope, _, result, actual, incorrect⟩
  rcases used result actual with ⟨use, consumed⟩
  exact ⟨scope, result, use, actual, incorrect, consumed⟩

end CWE
