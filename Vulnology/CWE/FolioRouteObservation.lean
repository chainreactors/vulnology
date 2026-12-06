import Vulnology.Theories.Material
import Vulnology.Theories.PythonFunctionReceipt

namespace CWE.FolioRoute
open PythonSource.FunctionReceipt

structure Sites where
  typeRead : Nat
  stateRead : Nat
  guard : Nat
  catalogue : Nat
  hold : Nat
  finish : Nat
  deriving Lean.FromJson

structure Trial where
  typed : Bool
  fresh : Bool
  cached : Bool
  active : Bool
  assumedType : Bool
  assumedState : Bool
  trace : List Nat
  destination : String
  storedType : String
  value : String
  deriving Lean.FromJson

structure Receipt extends Header where
  typeLocal : String
  stateLocal : String
  sites : Sites
  pythonType : String
  value : String
  phase : String
  sqliteVersion : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  sqliteVersion : String
  typed : Bool
  fresh : Bool
  protectedCatalogue : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (detail : PythonSource.FunctionReceipt.Error) | invalidSource | differentEngine | unknownElement
  | unknownPhase | missingControls | wrongClassification | wrongPhase | wrongTrace | wrongDeposit | wrongStoredItem
  | unknownTypePolicy | unknownStatePolicy | unknownConsequence
  deriving DecidableEq

private def Receipt.program (r : Receipt) (src : String) : Bool := Id.run do
  let [item,shelf,typed,fresh,kind,text] := r.parameters | return false
  let a := r.typeLocal
  let b := r.stateLocal
  let s := r.sites
  let between := PythonSource.codeBetween src
  return (a :: b :: r.parameters).Nodup && r.bodySite == s.typeRead &&
    [(s.typeRead,a),(s.stateRead,b),(s.guard,"if"),(s.catalogue,shelf),(s.hold,shelf),(s.finish,"return")].all
      (fun (site,name) => SourceByteSpan.identifier src site name) &&
    between s.typeRead s.stateRead (a ++ "=" ++ kind ++ "(" ++ item ++ ")is" ++ kind ++ "(0)if" ++ typed ++
      "else" ++ text ++ "(" ++ item ++ ").isdecimal()") &&
    between s.stateRead s.guard (b ++ "=" ++ shelf ++ ".connection.in_transactionif" ++ fresh ++ "else" ++ shelf ++ ".cached") &&
    between s.guard s.catalogue ("if" ++ a ++ "and" ++ b ++ ":") &&
    between s.catalogue s.hold (shelf ++ ".catalogue(" ++ item ++ ")else:") &&
    between s.hold s.finish (shelf ++ ".hold(" ++ item ++ ")") &&
    PythonSource.codeToEnd src s.finish ("return" ++ a ++ "," ++ b)

abbrev Trial.catalogued (t : Trial) := t.destination == "catalogue"

private def Trial.check (t : Trial) (r : Receipt) (number numericText active : Bool) : Except Error Unit := do
  if !t.cached || t.active != active then throw .wrongPhase
  if t.assumedType != (if t.typed then number else numericText) ||
      t.assumedState != (if t.fresh then t.active else t.cached) then throw .wrongClassification
  let indexed := t.assumedType && t.assumedState
  let s := r.sites
  if t.trace != [s.typeRead,s.stateRead,s.guard,if indexed then s.catalogue else s.hold,s.finish] then throw .wrongTrace
  if t.destination != (if indexed then "catalogue" else "holding") then throw .wrongDeposit
  if t.storedType != (if number then "integer" else "text") || t.value != r.value then throw .wrongStoredItem

structure Observation where
  number : Bool
  actual : Trial
  typedControl : Trial
  stateControl : Trial

def observe (r : Receipt) (src sr rr : String) (a : Review) : Except Error Observation := do
  (r.toHeader.check "witness-python-folio-route/1" src sr rr a.toApproval).mapError Error.header
  if !r.program src then throw .invalidSource
  if r.sqliteVersion.isEmpty || r.sqliteVersion != a.sqliteVersion then throw .differentEngine
  let (number, numericText) ← match r.pythonType, r.value with
    | "int", "17" => pure (true,true)
    | "str", "17" => pure (false,true)
    | "str", "folio" => pure (false,false)
    | _, _ => throw .unknownElement
  let active ← match r.phase with
    | "open" => pure true
    | "finished" => pure false
    | _ => throw .unknownPhase
  if r.trials.map (fun t => (t.typed,t.fresh)) != [(false,false),(false,true),(true,false),(true,true)] then
    throw .missingControls
  for t in r.trials do t.check r number numericText active
  let select := fun typed fresh => CheckedInput.require .missingControls
    (r.trials.find? fun t => t.typed == typed && t.fresh == fresh)
  return ⟨number, ← select a.typed a.fresh, ← select true a.fresh, ← select a.typed true⟩

end CWE.FolioRoute
