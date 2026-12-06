import Vulnology.Theories.Material
import Vulnology.Mod.ThrownCleanup
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ThrownCleanup.Python

open PythonSource.FunctionReceipt

structure Input where
  trigger : Bool
  action : Nat
  captureExit : Bool
  deriving Lean.FromJson, BEq

structure Sites where
  saved : Nat
  written : Nat
  sample : Nat
  raised : Nat
  restored : Nat
  other : Nat
  wrong : Nat
  deriving Lean.FromJson

structure Trial extends Input where
  initial : List Nat
  during : List (List Nat)
  trace : List Nat
  raisedSite : Option Nat
  after : Option (List Nat)

/-- Explicit null indicates that an exception was absent or an exit sample was withheld.
A missing field cannot silently supply either fact. -/
instance : Lean.FromJson Trial where
  fromJson? j := do
    return ⟨← Lean.fromJson? j, ← j.getObjValAs? _ "initial", ← j.getObjValAs? _ "during",
      ← j.getObjValAs? _ "trace", ← Lean.fromJson? (← j.getObjVal? "raisedSite"),
      ← Lean.fromJson? (← j.getObjVal? "after")⟩

structure Report extends Header where
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Contract where
  invocation : Input
  field : Nat
  boundary : String
  exceptionSite : Nat
  due : Option Bool
  required : Option Nat
  unusual : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  invocation : Input
  field : Nat
  contract : Option Contract
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | differentSource | differentTrials
  | differentActions | differentException | differentState | missingTrial | ambiguousTrial
  | unknownContract | differentContract | missingField | unknownDuty | unknownRequirement
  | unobservedBoundary
  deriving DecidableEq

private def Report.matches (r : Report) (source : String) : Bool :=
  let s := r.sites
  r.bodySite == s.saved && r.toHeader.matchesStatements source ["board","trigger","action","fault","sample"] [
    (some s.saved,"    ","saved = board[0]"),(some s.written,"    ","board[0] = saved + 1"),(none,"    ","try:"),
    (some s.sample,"        ","sample(board)"),(none,"        ","if trigger:"),(some s.raised,"            ","raise fault()"),
    (none,"    ","finally:"),(none,"        ","if action == 1:"),(some s.restored,"            ","board[0] = saved"),
    (none,"        ","elif action == 2:"),(some s.other,"            ","board[1] = saved"),
    (none,"        ","elif action == 3:"),(some s.wrong,"            ","board[0] = saved + 2")]

private def inputs : List Input :=
  [false,true].flatMap (fun trigger => [0,1,2,3].map (fun action => ⟨trigger,action,true⟩)) ++ [⟨true,0,false⟩]

private def Trial.check (t : Trial) (s : Sites) : Except Error Unit := do
  let result : List Nat × List Nat ← match t.action with
    | 0 => pure ([],[3,8])
    | 1 => pure ([s.restored],[2,8])
    | 2 => pure ([s.other],[3,2])
    | 3 => pure ([s.wrong],[4,8])
    | _ => throw .differentActions
  let (action,after) := result
  let raised := if t.trigger then some s.raised else none
  if t.raisedSite != raised then throw .differentException
  if t.trace != [s.saved,s.written,s.sample] ++ raised.toList ++ action then throw .differentActions
  if t.initial != [2,8] || t.during != [[3,8]] || t.after != (if t.captureExit then some after else none) then
    throw .differentState

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-card-restore/1" source sr rr a.toApproval).mapError .header
  if !r.matches source then throw .differentSource
  if r.trials.map Trial.toInput != inputs then throw .differentTrials
  r.trials.forM (fun t => t.check r.sites)
  let t ← CheckedInput.lookupUnique .missingTrial .ambiguousTrial a.invocation (r.trials.map fun t => (t.toInput,t))
  let c ← CheckedInput.require .unknownContract a.contract
  if c.invocation != a.invocation || c.field != a.field || c.boundary != "caller-exit" || c.exceptionSite != r.sites.raised then
    throw .differentContract
  if a.field ≥ t.initial.length then throw .missingField
  let due ← CheckedInput.require .unknownDuty c.due
  let required ← if due then some <$> CheckedInput.require .unknownRequirement c.required else pure none
  let actual ← t.after.mapM (fun values => CheckedInput.require .missingField values[a.field]?)
  if t.raisedSite.isSome && due && actual.isNone then throw .unobservedBoundary
  return ⟨t.raisedSite.isSome,c.unusual,required,actual⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.violation
  decideMeaning _ := inferInstance

end CWE.ThrownCleanup.Python
