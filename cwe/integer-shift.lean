/-! Actual integer shift operations, independent of result correctness/use.
The host binds Word to the actual integer operand and its operative bit width
(after language promotions), not the magnitude's minimum bit length. -/
namespace CWE

inductive BitwiseShiftDirection where
  | left | right
  deriving DecidableEq

structure IntegerShift (Occurrence Word : Type) where
  inScope : Occurrence → Prop
  executed : Occurrence → Word → BitwiseShiftDirection → Int → Prop
  bits : Word → Nat
  positiveWidth : ∀ word, 0 < bits word

abbrev IntegerShift.ValidCount (m : IntegerShift Occurrence Word) (word : Word) (amount : Int) : Prop :=
  0 ≤ amount ∧ amount < (m.bits word : Int)

end CWE
