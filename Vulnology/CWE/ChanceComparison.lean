import Vulnology.CWE.FiniteOutputLaw

namespace CWE.FiniteRandomness

/-- Compare measured chances by cross multiplication. Finite laws have positive
total mass; callers supplying a probability bound validate its denominator. -/
def Concentration.lessThan (a b : Concentration) :=
  b.denominator * a.numerator < b.numerator * a.denominator

instance (a b : Concentration) : Decidable (a.lessThan b) :=
  inferInstanceAs (Decidable (b.denominator * a.numerator < b.numerator * a.denominator))

theorem Concentration.lessThan_irrefl (a : Concentration) : ¬ a.lessThan a := by
  simp [lessThan, Nat.mul_comm]

end CWE.FiniteRandomness
