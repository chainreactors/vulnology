import Vulnology.Theories.Material
import Vulnology.CWE.FiniteOutputHistory
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ColorSequence
open OutputHistory PythonSource.FunctionReceipt

structure Trial where
  ticket : Nat
  draws : List Nat
  yields : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  cards : List (Nat × Nat)
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  interpreterRevision : String
  cards : List (Nat × Nat)
  inputDomain : Option String
  prior : List Nat
  visible : Option Bool
  productMinimum : Option Nat
  rangeComparison : Option Nat
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentBody
  | differentCards | invalidDomain | unknownDraw | unknownVisibility | missingProductMinimum
  | missingRangeComparison | incompleteTrials | differentDraw | differentYields
  deriving DecidableEq

inductive Facet where | limit | exact | range

inductive Check where | limit (minimum : Nat) | exact | range (comparison : Nat)

def Facet.check (f : Facet) (a : Review) : Except Error Check := do
  match f with
  | .limit => return .limit (← CheckedInput.require .missingProductMinimum a.productMinimum)
  | .exact => return .exact
  | .range => return .range (← CheckedInput.require .missingRangeComparison a.rangeComparison)

structure Evidence where
  table : Table Nat
  prior : List Nat
  check : Check

def Evidence.meaning (e : Evidence) : Prop :=
  let scheme := RandomScheme.observed e.table.series
  match e.check with
  | .limit n => GenerationOfPredictableNumbersOrIdentifiers scheme () (minimumWidth e.prior n)
  | .exact => PredictableExactValueFromPreviousValues scheme () e.prior
  | .range n => PredictableValueRangeFromPreviousValues scheme () e.prior n

instance (e : Evidence) : Decidable e.meaning := by
  rcases e with ⟨t,h,check⟩
  cases check with
  | limit n => exact decidable_of_iff _ (t.minimum_iff h n).symm
  | exact => exact decidable_of_iff _ (t.exact_iff h).symm
  | range n => exact decidable_of_iff _ (t.range_iff h n).symm

def inspect (f : Facet) (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-color-sequence/1" source sr rr a.toApproval).mapError Error.header
  if a.interpreterRevision != r.python_sha256 then throw .differentInterpreter
  if r.entry != "swatches" || r.parameters != ["draw","bound","cards"] ||
      source != "def swatches(draw, bound, cards):\n    first, second = cards[draw(bound)]\n    yield first\n    yield second\n" then
    throw .differentBody
  if a.cards != r.cards then throw .differentCards
  let size := r.cards.length
  if size = 0 || size > 64 || r.cards.any (fun (x,y) => x > 65535 || y > 65535) then throw .invalidDomain
  let random ← match a.inputDomain with
    | some "random draw with every index feasible" => pure true
    | some "enumeration with every index feasible" => pure false
    | _ => throw .unknownDraw
  let shown ← CheckedInput.require .unknownVisibility a.visible
  if r.trials.map Trial.ticket != List.range size then throw .incompleteTrials
  let rows ← (r.cards.zip r.trials).mapM fun ((x,y),trial) => do
    if trial.draws != [size] then throw .differentDraw
    let [first, second] := trial.yields | throw .differentYields
    if (first,second) != (x,y) then throw .differentYields
    return ([first],second)
  return ⟨⟨rows, fun _ => shown, random⟩, a.prior, ← f.check a⟩

def rule (f : Facet) : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect f
  meaning := Evidence.meaning
  decideMeaning _ := inferInstance

end CWE.ColorSequence
