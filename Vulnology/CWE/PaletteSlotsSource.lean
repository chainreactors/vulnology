import Vulnology.Theories.Material
import Vulnology.CWE.PairRepresentation
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PaletteSlots
open PairRepresentation PythonSource.FunctionReceipt

structure Trial where
  layout : String
  edges : List Nat
  transitions : List Nat
  deriving Lean.FromJson
structure Report extends Header where
  trials : List Trial
  deriving Lean.FromJson
structure Review extends Approval where
  interpreterRevision : String
  current : String
  alternatives : Option (List String)
  comparison : Option String
  observable : Option String
  deriving Lean.FromJson
inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentBody
  | unknownLayout | incompleteTrials | differentGraph | differentTransitions | unknownAlternatives
  | duplicateAlternative | unknownComparison | unknownObservable
  deriving DecidableEq

def body : String := r#"def update(layout, left, right, index, value, inspect):
    if layout == "flat":
        slots = [left, right]
        inspect(slots)
        slots[index] = value
        inspect(slots)
        return slots[0], slots[1]
    first = [left]
    second = {"shared": first, "separate": [right]}[layout]
    slots = [first, second]
    inspect(slots)
    slots[index][0] = value
    inspect(slots)
    return slots[0][0], slots[1][0]
"#

def layoutOf : String → Except Error Layout
  | "flat" => .ok .flat | "separate" => .ok .separate | "shared" => .ok .shared | _ => .error .unknownLayout

def edges : Layout → List Nat | .flat => [] | .separate => [0,1] | .shared => [0,0]

private def bitPairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def transitions (l : Layout) : List Nat :=
  bitPairs.flatMap fun (left,right) =>
    let seed := l.seed ⟨left,right⟩
    bitPairs.map fun (key,value) =>
      let next := l.put seed ⟨key,value⟩
      8 * seed.left.toNat + 4 * seed.right.toNat + 2 * next.left.toNat + next.right.toNat

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Study := do
  (r.toHeader.check "witness-python-palette-slots/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreterRevision then throw .differentInterpreter
  if source != body || r.entry != "update" || r.parameters != ["layout","left","right","index","value","inspect"] then
    throw .differentBody
  let observed ← r.trials.mapM fun t => do
    let l ← layoutOf t.layout
    if t.edges != edges l || t.edges.eraseDups.length + 1 != l.containers then throw .differentGraph
    if t.transitions != transitions l then throw .differentTransitions
    pure l
  if observed != layouts then throw .incompleteTrials
  if a.comparison != some "distinct reachable mutable containers" then throw .unknownComparison
  if a.observable != some "both Boolean fields after every finite sequence of indexed writes" then throw .unknownObservable
  let current ← layoutOf a.current
  let alternatives ← (← CheckedInput.require .unknownAlternatives a.alternatives).mapM layoutOf
  if !alternatives.Nodup then throw .duplicateAlternative
  return ⟨current,alternatives⟩

def rule : SourceInspection.Rule Report Review Error Study where
  inspect := inspect
  meaning := Study.violation
  decideMeaning _ := inferInstance

end CWE.PaletteSlots
