namespace NaturalThreshold

/-- Evidence deciding whether a natural-valued quantity is strictly below a required minimum.
An upper bound supports a shortfall; a lower bound supports meeting the minimum. -/
inductive Bound (minimum : Nat) where
  | below (upper : Nat) (short : upper < minimum)
  | enough (lower : Nat) (meets : minimum ≤ lower)

def Bound.permits {n : Nat} : Bound n → Nat → Prop
  | .below upper _, value => value ≤ upper
  | .enough lower _, value => lower ≤ value

def Bound.shortfall {n : Nat} : Bound n → Bool
  | .below .. => true
  | .enough .. => false

theorem Bound.agrees {minimum value : Nat} (b : Bound minimum) (permitted : b.permits value) :
    b.shortfall = true ↔ value < minimum := by
  cases b with
  | below _ h => exact ⟨fun _ => Nat.lt_of_le_of_lt permitted h, fun _ => rfl⟩
  | enough _ h => exact ⟨Bool.noConfusion, fun gap => (Nat.not_lt.mpr (Nat.le_trans h permitted) gap).elim⟩

inductive Error where
  | reversed | missingLower | missingUpper | overlap
  deriving DecidableEq

/-- Reject contradictory evidence first. A strict upper or inclusive lower can decide on
its own. Every natural value meets an explicitly supplied minimum of zero. -/
def classify (minimum : Nat) (lower upper : Option Nat) : Except Error (Bound minimum) := do
  if let (some lo, some hi) := (lower, upper) then
    if hi < lo then throw .reversed
  if zero : minimum = 0 then return .enough 0 (Nat.le_of_eq zero)
  if let some hi := upper then
    if short : hi < minimum then return .below hi short
  if let some lo := lower then
    if meets : minimum ≤ lo then return .enough lo meets
  if lower.isNone then throw .missingLower
  if upper.isNone then throw .missingUpper
  throw .overlap

/-- Every value supported by the supplied bounds satisfies the returned certificate. -/
theorem classify_permits {minimum value : Nat} {lower upper : Option Nat} {b : Bound minimum}
    (lo : ∀ n, lower = some n → n ≤ value) (hi : ∀ n, upper = some n → value ≤ n)
    (checked : classify minimum lower upper = .ok b) : b.permits value := by
  cases lower <;> cases upper <;> simp [classify, pure, bind, Except.pure, Except.bind, throw] at checked
  all_goals (repeat' split at checked) <;> cases checked <;> simp_all [Bound.permits]

end NaturalThreshold
