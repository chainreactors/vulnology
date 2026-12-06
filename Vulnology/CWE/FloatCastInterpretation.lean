import Vulnology.CWE.FractionalPrecision
import Vulnology.CWE.NumericNarrowing
import Vulnology.Theories.BinaryFloat

namespace CWE.FloatCast

/-- Signed exact counts in units of the least positive binary64 subnormal.
The bound is an inclusive absolute error, expressed as a rational number. -/
structure Evidence where
  input : Int
  result : Int
  numerator : Nat
  denominator : Nat
  positiveDenominator : 0 < denominator

def Evidence.exceeds (e : Evidence) (x y : Int) : Bool :=
  Nat.blt (e.numerator * BinaryFloat.scale) ((y - x).natAbs * e.denominator)

def Evidence.within (e : Evidence) (x y : Int) : Prop := e.exceeds x y = false

theorem Evidence.within_iff (e : Evidence) (x y : Int) :
    e.within x y ↔ (y - x).natAbs * e.denominator ≤ e.numerator * BinaryFloat.scale := by
  simp [within, exceeds, ← Bool.not_eq_true]

def fraction (x : Int) := x % Int.ofNat BinaryFloat.scale

def Evidence.calculation (e : Evidence) (use : Int → SensitiveUse → Prop) : Calculation Unit Int where
  inScope _ := True
  produced _ r := r = e.result
  correct _ r := e.within e.input r
  consumed _ := use

def Evidence.precision (e : Evidence) (use : Int → SensitiveUse → Prop) :
    FractionalProcessing Unit Int Int Int where
  calculation := e.calculation use
  exact _ := e.input
  represented _ r := r = e.result
  fraction := fraction
  adequate _ := e.within
  process _ := id

def Evidence.conversion (e : Evidence) (use : Int → SensitiveUse → Prop) : NumericConversion Unit Int where
  calculation := e.calculation use
  sourceValue _ := e.input
  sourceBits _ := BinaryFloat.Format.binary64.width
  targetBits _ := BinaryFloat.Format.binary32.width
  preservesData _ r := r = e.input

theorem precision_iff (e : Evidence) (use) : InsufficientRealNumberPrecision (e.precision use) () ↔
    fraction e.result ≠ fraction e.input ∧ ¬ e.within e.input e.result := by
  simp [InsufficientRealNumberPrecision, Evidence.precision, Evidence.calculation, Evidence.within_iff]

theorem conversion_iff (e : Evidence) (use) : IncorrectNumericConversion (e.conversion use) () ↔
    ¬ e.within e.input e.result := by
  simp [IncorrectNumericConversion, Evidence.conversion, Evidence.calculation]

theorem truncation_iff (e : Evidence) (use) : NumericTruncation (e.conversion use) () ↔
    ¬ e.within e.input e.result := by
  constructor
  · exact fun h => (conversion_iff ..).mp (numericTruncation_implies_incorrectNumericConversion h)
  · intro bad
    refine ⟨trivial, (by decide : 32 < 64), e.result, rfl, ?_, bad⟩
    change e.result ≠ e.input
    intro same
    exact bad (by simp [Evidence.within_iff, same])

end CWE.FloatCast
