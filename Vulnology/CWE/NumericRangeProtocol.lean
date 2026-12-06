import Vulnology.CWE.NumericRangeModel

/-! A range guard whose trace records checks separately from admission. The
raw-input entry rejects reversed bounds and appends every precise result.
It does not invent a default range or assume machine-width integer behavior. -/
namespace CWE.NumericRangeProtocol

structure Request where
  range : IntegerRange
  value : Int

structure Verdict where
  upper : Option Bool
  lower : Option Bool
  accepted : Bool
  deriving DecidableEq

abbrev Checker := Request → Verdict

def repaired (request : Request) : Verdict :=
  if request.value ≤ request.range.upper then
    let lower := decide (request.range.lower ≤ request.value)
    ⟨some true, some lower, lower⟩
  else ⟨some false, none, false⟩

def maximumOnly (request : Request) : Verdict :=
  let upper := decide (request.value ≤ request.range.upper)
  ⟨some upper, none, upper⟩

def pretendMinimum (request : Request) : Verdict :=
  let upper := decide (request.value ≤ request.range.upper)
  ⟨some upper, some true, upper⟩

def ignoreMinimum (request : Request) : Verdict :=
  let upper := decide (request.value ≤ request.range.upper)
  let lower := decide (request.range.lower ≤ request.value)
  ⟨some upper, some lower, upper⟩

def model (check : Checker) : NumericRangeValidation Request where
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun request => some (check request).accepted }
  range := Request.range
  value := Request.value
  upperCheck := fun request => (check request).upper
  lowerCheck := fun request => (check request).lower

/-- The lower evidence comes from a proved natural-number domain, rather
than an extra local comparison. The interpretation must preserve this type. -/
def naturalModel (maximum : Nat) : NumericRangeValidation Nat where
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun value => some (decide (value ≤ maximum)) }
  range := fun _ => ⟨0, maximum, Int.ofNat_nonneg maximum⟩
  value := Int.ofNat
  upperCheck := fun value => some (decide (value ≤ maximum))
  lowerCheck := fun _ => some true

structure RawInput where
  occurrence : Nat
  minimum : Int
  maximum : Int
  value : Int
  deriving DecidableEq

inductive Failure where
  | reversedBounds (minimum maximum : Int)
  deriving DecidableEq

structure Audit where
  input : RawInput
  result : Except Failure Verdict

def execute (check : Checker) (input : RawInput) (history : List Audit) : Except Failure Verdict × List Audit :=
  let result := if ordered : input.minimum ≤ input.maximum then
    .ok (check ⟨⟨input.minimum, input.maximum, ordered⟩, input.value⟩)
    else .error (.reversedBounds input.minimum input.maximum)
  (result, history ++ [⟨input, result⟩])

theorem repaired_upper_correct (request) : (model repaired).upperValidation.Correct request := by
  by_cases upper : request.value ≤ request.range.upper
  · exact ⟨true, by simp [NumericRangeValidation.upperValidation, model, repaired, upper],
      by simp [Decision.Agrees, NumericRangeValidation.upperValidation, model, upper]⟩
  · exact ⟨false, by simp [NumericRangeValidation.upperValidation, model, repaired, upper],
      by simp [Decision.Agrees, NumericRangeValidation.upperValidation, model, upper]⟩

theorem repaired_excludes (request) : ¬ NumericRangeComparisonWithoutMinimumCheck (model repaired) request := by
  by_cases upper : request.value ≤ request.range.upper
  · apply minimumVerified_excludes_missingMinimum
    exact ⟨decide (request.range.lower ≤ request.value), by simp [model, repaired, upper], of_decide_eq_true⟩
  · apply upperRejected_excludes_missingMinimum
    simp [model, repaired, upper]

theorem repaired_accepted_iff (request) : (repaired request).accepted = true ↔ request.range.Contains request.value := by
  by_cases upper : request.value ≤ request.range.upper <;>
    simp [repaired, IntegerRange.Contains, upper]

theorem natural_lower_verified (maximum value : Nat) : (naturalModel maximum).MinimumVerified value :=
  ⟨true, rfl, fun _ => Int.ofNat_nonneg value⟩

theorem natural_excludes (maximum value : Nat) :
    ¬ NumericRangeComparisonWithoutMinimumCheck (naturalModel maximum) value :=
  minimumVerified_excludes_missingMinimum (natural_lower_verified maximum value)

theorem execute_rejects_reversed (check input history)
    (reversed : input.maximum < input.minimum) :
    execute check input history =
      (.error (.reversedBounds input.minimum input.maximum),
        history ++ [⟨input, .error (.reversedBounds input.minimum input.maximum)⟩]) := by
  simp [execute, Int.not_le.mpr reversed]

theorem execute_preserves_audit (check input history) :
    (execute check input history).2 = history ++ [⟨input, (execute check input history).1⟩] := rfl

end CWE.NumericRangeProtocol
