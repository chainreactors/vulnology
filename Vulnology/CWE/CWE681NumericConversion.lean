import Vulnology.CWE.Calculation

/-! CWE-681, Base. Actual conversion results violate the approved numeric
conversion policy. Later sensitive use is a separate consequence. -/
namespace CWE

abbrev IncorrectNumericConversion (m : NumericConversion Request Value) (request : Request) : Prop :=
  m.calculation.inScope request ∧ ∃ result,
    m.calculation.produced request result ∧ ¬ m.calculation.correct request result

end CWE
