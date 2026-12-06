import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.Theories.SourceBodyToken

namespace CWE.Halstead

abbrev Role := SourceBodyTokens.Role
abbrev Token := SourceBodyTokens.Token

structure Counts where
  distinctOperators : Nat
  distinctOperands : Nat
  totalOperators : Nat
  totalOperands : Nat
  deriving DecidableEq

def counts (tokens : List Token) : Counts :=
  let (operators, operands) := tokens.partition (fun token => decide (token.role = .operator))
  let distinct := fun (group : List Token) => (group.map fun token => token.spelling).eraseDups.length
  ⟨distinct operators, distinct operands, operators.length, operands.length⟩

inductive Measure where
  | vocabulary
  | length
  | volume
  | difficulty
  | effort

inductive Error where
  | emptyVocabulary
  | noDistinctOperands
  deriving DecidableEq

structure Ratio where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator

def Ratio.whole (value : Nat) : Ratio := ⟨value, 1, by decide⟩

/-- A value is either rational or an exact nonnegative multiple of `log₂ base`. -/
inductive Value where
  | rational (value : Ratio)
  | logarithmic (coefficient : Ratio) (base : Nat) (positiveBase : 0 < base)

/-- Index the approval by measure so a threshold approved for one scale cannot
be applied to another. -/
structure Limit (kind : Measure) where
  value : Ratio

def Limit.whole {kind : Measure} (value : Nat) : Limit kind := ⟨.whole value⟩

private def exceedsLogCutoff (base left right : Nat) : Bool :=
  match left.gcd right with
  | 0 => false -- Both exponents are zero.
  | g + 1 => 2 ^ (left / (g + 1)) < base ^ (right / (g + 1))

def Above {kind : Measure} (actual : Value) (limit : Limit kind) : Prop :=
  match actual with
  | .rational value =>
      limit.value.numerator * value.denominator < value.numerator * limit.value.denominator
  | .logarithmic scale base _ =>
      -- Clear denominators and cancel the common exponent factor before comparing powers.
      exceedsLogCutoff base (limit.value.numerator * scale.denominator)
        (scale.numerator * limit.value.denominator) = true

instance {kind : Measure} (actual : Value) (limit : Limit kind) : Decidable (Above actual limit) := by
  cases actual <;> unfold Above <;> infer_instance

private def Counts.vocabulary (sample : Counts) : Nat := sample.distinctOperators + sample.distinctOperands
private def Counts.length (sample : Counts) : Nat := sample.totalOperators + sample.totalOperands

private def Counts.difficulty (sample : Counts) : Except Error Ratio :=
  match sample.distinctOperands with
  | 0 => .error .noDistinctOperands
  | n + 1 => .ok ⟨sample.distinctOperators * sample.totalOperands, 2 * (n + 1), by omega⟩

private def Counts.logarithmic (sample : Counts) (scale : Ratio) : Except Error Value :=
  match sample.vocabulary with
  | 0 => .error .emptyVocabulary
  | n + 1 => .ok (.logarithmic scale (n + 1) (Nat.succ_pos n))

def measure (kind : Measure) (tokens : List Token) : Except Error Value := do
  let sample := counts tokens
  match kind with
  | .vocabulary => return .rational (.whole sample.vocabulary)
  | .length => return .rational (.whole sample.length)
  | .volume => sample.logarithmic (.whole sample.length)
  | .difficulty => return .rational (← sample.difficulty)
  | .effort =>
      let factor ← sample.difficulty
      sample.logarithmic { factor with numerator := factor.numerator * sample.length }

end CWE.Halstead
