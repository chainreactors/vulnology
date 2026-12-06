import Vulnology.CWE.CalculationCore

/-! CWE-682, Pillar. Incorrect results must actually be consumed in security
decisions or resource management. An unused bad result is insufficient. -/
namespace CWE

abbrev IncorrectCalculation (m : Calculation Request Result) (request : Request) : Prop :=
  m.inScope request ∧ ∃ result use, m.produced request result ∧
    ¬ m.correct request result ∧ m.consumed request result use

theorem noReturnedValue_excludes_incorrectCalculation {returned : Option Value}
    {approved : Value → Prop} {used : Value → SensitiveUse → Prop} (absent : returned = none) :
    ¬ IncorrectCalculation (Calculation.fromReturn returned approved used) () := by
  rintro ⟨_, value, _, actual, _⟩
  change returned = some value at actual
  rw [absent] at actual
  cases actual

theorem correctCalculations_exclude_incorrectCalculation
    {m : Calculation Request Result}
    (correct : ∀ request result, m.inScope request → m.produced request result →
      m.correct request result) (request : Request) : ¬ IncorrectCalculation m request := by
  rintro ⟨scope, result, _, produced, wrong, _⟩
  exact wrong (correct request result scope produced)

end CWE
