/-! CWE-369, Base. An actual division operation uses a zero denominator. No
crash or later sensitive use is required by this definition. -/
namespace CWE

structure Division (Request : Type u) (Number : Type v) where
  inScope : Request → Prop
  executed : Request → Number → Number → Prop
  isZero : Number → Prop

abbrev DivideByZero (m : Division Request Number) (request : Request) : Prop :=
  m.inScope request ∧ ∃ numerator denominator,
    m.executed request numerator denominator ∧ m.isZero denominator

theorem nonzeroDivisors_exclude_divideByZero {m : Division Request Number}
    (guard : ∀ request numerator denominator, m.inScope request →
      m.executed request numerator denominator → ¬ m.isZero denominator) (request : Request) :
    ¬ DivideByZero m request := by
  rintro ⟨scope, numerator, denominator, executed, zero⟩
  exact guard request numerator denominator scope executed zero

end CWE
