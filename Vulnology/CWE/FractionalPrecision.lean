import Vulnology.CWE.CWE682IncorrectCalculation

namespace CWE

/-- The continuation fixes every other input of this occurrence. Replacing
only the real representation by the specified value gives the reference
result. A fractional observation may include precision as well as value. -/
structure FractionalProcessing (Request Number Fraction Result : Type) where
  calculation : Calculation Request Result
  exact : Request → Number
  represented : Request → Number → Prop
  fraction : Number → Fraction
  adequate : Request → Number → Number → Prop
  process : Request → Number → Result

def InsufficientRealNumberPrecision (m : FractionalProcessing Q N F R) (q : Q) : Prop :=
  m.calculation.inScope q ∧ ∃ n, m.represented q n ∧
    m.fraction n ≠ m.fraction (m.exact q) ∧ ¬ m.adequate q (m.exact q) n ∧
    m.calculation.produced q (m.process q n) ∧ ¬ m.calculation.correct q (m.process q n) ∧
    m.calculation.correct q (m.process q (m.exact q))

theorem fractional_precision_implies_682 {m : FractionalProcessing Q N F R} {q : Q}
    (bad : InsufficientRealNumberPrecision m q)
    (used : ∀ n, m.represented q n → m.calculation.produced q (m.process q n) →
      ¬ m.calculation.correct q (m.process q n) →
      ∃ use, m.calculation.consumed q (m.process q n) use) : IncorrectCalculation m.calculation q := by
  obtain ⟨scope, n, represented, _, _, actual, wrong, _⟩ := bad
  obtain ⟨use, consumed⟩ := used n represented actual wrong
  exact ⟨scope, m.process q n, use, actual, wrong, consumed⟩

theorem surviving_precision_excludes_1339 {m : FractionalProcessing Q N F R} {q : Q}
    (survives : ∀ n, m.represented q n → m.calculation.correct q (m.process q n)) :
    ¬ InsufficientRealNumberPrecision m q := by
  rintro ⟨_, n, repr, _, _, _, wrong, _⟩
  exact wrong (survives n repr)

theorem unused_fractional_error :
    ∃ m : FractionalProcessing Unit Bool Bool Bool,
      InsufficientRealNumberPrecision m () ∧ ¬ IncorrectCalculation m.calculation () := by
  let m : FractionalProcessing Unit Bool Bool Bool := {
    calculation := { inScope := fun _ => True, produced := fun _ r => r = false,
                     correct := fun _ r => r = true, consumed := fun _ _ _ => False }
    exact := fun _ => true, represented := fun _ n => n = false
    fraction := id, adequate := fun _ expected actual => actual = expected, process := fun _ n => n }
  exact ⟨m, ⟨trivial, false, rfl, Bool.false_ne_true, Bool.false_ne_true, rfl, Bool.false_ne_true, rfl⟩,
    fun ⟨_, _, _, _, _, consumed⟩ => consumed⟩

end CWE
