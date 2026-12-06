/-! Small executable transformations shared by semantic profiles. -/
namespace DataTransform

universe u v

/-- Remove one complete occurrence, without rescanning newly joined data. -/
def eraseFirst {Element : Type u} [BEq Element] (pattern : List Element) :
    List Element → List Element
  | [] => []
  | head :: tail =>
    if pattern.isPrefixOf (head :: tail) then (head :: tail).drop pattern.length
    else head :: eraseFirst pattern tail

theorem eraseFirst_sublist {Element : Type u} [BEq Element] (pattern input : List Element) :
    List.Sublist (eraseFirst pattern input) input := by
  induction input with
  | nil => exact .slnil
  | cons head tail ih =>
    simp only [eraseFirst]
    split
    · exact List.drop_sublist _ _
    · exact .cons₂ head ih

def containsFragment {Element : Type u} [BEq Element] (pattern : List Element) :
    List Element → Bool
  | [] => pattern.isEmpty
  | head :: tail => pattern.isPrefixOf (head :: tail) || containsFragment pattern tail

/-- Only the transformed value can cross this boundary. -/
def transformThenValidate {Input : Type u} {Output : Type v}
    (transform : Input → Output) (valid : Output → Prop) [DecidablePred valid]
    (input : Input) : Option Output :=
  let output := transform input
  if valid output then some output else none

theorem transformThenValidate_returns_valid {Input : Type u} {Output : Type v}
    {transform : Input → Output} {valid : Output → Prop} [DecidablePred valid]
    {input : Input} {output : Output}
    (delivered : transformThenValidate transform valid input = some output) : valid output := by
  dsimp only [transformThenValidate] at delivered
  split at delivered
  · cases delivered
    assumption
  · contradiction

end DataTransform
