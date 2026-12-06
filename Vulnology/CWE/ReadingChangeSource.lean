import Vulnology.Theories.Material
import Vulnology.CWE.FloatingComparison
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.BinaryFloat

namespace CWE.ReadingChange
open PythonSource.FunctionReceipt

structure Inputs where
  start : Nat
  increment : Nat
  expected : Nat
  deriving Lean.FromJson, DecidableEq, BEq

structure Trial extends Inputs where
  operands : List Nat
  endBits : Nat
  changeBits : Nat
  matched : Bool
  deriving Lean.FromJson

structure Report extends Header where
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  input : Inputs
  requirement : Option String
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | wrongBody | missingInput | ambiguousInput
  | differentOperands | differentSum | differentChange | differentComparison | unknownRequirement
  | representation (why : BinaryFloat.Error)
  deriving DecidableEq

/-- This source fragment starts with exact nonnegative integer inputs. The
callee's two binary64 operations each round separately to nearest, ties to
even. Every comparison here uses decoded numeric values in common units. -/
private def nonnegative (word : Nat) : Except Error Nat := do
  let value ← (BinaryFloat.decode .binary64 word).mapError Error.representation
  if value.negative then throw .differentOperands
  return value.magnitude

private def rounded (exactValue word : Nat) (wrong : Error) : Except Error Nat := do
  let actual ← nonnegative word
  if exactValue > BinaryFloat.unitsAt .binary64 BinaryFloat.Format.binary64.lastFinite ||
      !BinaryFloat.nearest .binary64 exactValue word then throw wrong
  return actual

structure Evidence where
  ideal : Nat × Nat
  actual : Nat × Nat
  expected : Bool

def equal (v : Nat × Nat) : Bool := v.1 == v.2

abbrev Evidence.violation (e : Evidence) := FloatingPointComparisonWithIncorrectOperator
  (FloatingComparison.observed e.ideal e.actual equal e.expected False) ()

instance (e : Evidence) : Decidable e.violation :=
  decidable_of_iff (equal e.ideal = e.expected ∧ equal e.actual ≠ e.expected)
    (FloatingComparison.observed_iff ..).symm

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-reading-change/1" source sr rr a.toApproval).mapError Error.header
  if r.parameters != ["start","increment","expected"] || !PythonSource.codeToEnd source r.bodySite
      "end=start+incrementchange=end-startreturnend,change,change==expected" then throw .wrongBody
  let t ← CheckedInput.lookupUnique .missingInput .ambiguousInput a.input (r.trials.map fun t => (t.toInputs,t))
  let [x,y,z] := t.operands | throw .differentOperands
  let start ← nonnegative x
  let increment ← nonnegative y
  let expected ← nonnegative z
  if [start,increment,expected] != ([t.start,t.increment,t.expected].map (· * BinaryFloat.scale)) then
    throw .differentOperands
  let sum ← rounded (start + increment) t.endBits .differentSum
  if sum < start then throw .differentSum
  let change ← rounded (sum - start) t.changeBits .differentChange
  if t.matched != equal (change,expected) then throw .differentComparison
  let requirement ← CheckedInput.require .unknownRequirement a.requirement
  let answer ← match requirement with
    | "exact change" => pure (equal (increment,expected))
    | "represented change" => pure t.matched
    | _ => throw .unknownRequirement
  return ⟨(increment,expected),(change,expected),answer⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.ReadingChange
