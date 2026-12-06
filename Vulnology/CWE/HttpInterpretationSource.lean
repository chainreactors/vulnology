import Vulnology.Theories.Material
import Vulnology.CWE.HttpInterpretation
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.HTTPInterpretation.Source

structure View where
  method : String
  target : String
  status : Nat
  version : String
  headerEnd : Nat
  messageEnd : Nat
  body : String
  deriving Lean.FromJson, DecidableEq

structure Run where
  name : String
  direction : Direction
  intermediary : View
  intermediaryDigest : String
  destinationDigest : String
  events : List String
  sourceSite : Nat
  wireBytes : Nat
  destination : View
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  go_sha256 : String
  goVersion : String
  python_sha256 : String
  dispatchRevision : String
  requestReaderRevision : String
  responseReaderRevision : String
  inspectSite : Nat
  deliverSite : Nat
  trials : List Run
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  goVersion : String
  goRevision : String
  pythonRevision : String
  dispatchRevision : String
  requestReaderRevision : String
  responseReaderRevision : String
  deployment : Option String
  intermediary : Option String
  destination : Option String
  selected : Option String
  inputClass : Option String
  judgedDigest : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | differentRelay | missingRoute | differentRoute
  | differentInventory | differentMessage | differentOccurrence | differentWire | invalidView | missingSelection | unknownSelection
  | duplicateSelection | missingClassification | differentClassification | differentJudgedWire
  deriving DecidableEq

private structure Frame where
  direction : Direction
  literal : String
  wireBytes : Nat
  digest : String

private def frame : String → Option Frame
  | "read" => some ⟨.request,"\"GET /swatch HTTP/1.1\\r\\nHost: colors.invalid\\r\\n\\r\\n\"",46,"f283efbb74c4c36e6cf374009864553034031fbfa4bb0577df5dd9463340a5fe"⟩
  | "write" => some ⟨.request,"\"POST /palette HTTP/1.1\\r\\nHost: colors.invalid\\r\\nContent-Length: 4\\r\\n\\r\\nblue\"",71,"ab97eaec3802466aa6c6d5a63308c37ef6d4798fae1b80c8ec17c5d10ed4dbd5"⟩
  | "color" => some ⟨.response,"\"HTTP/1.1 200 OK\\r\\nContent-Length: 4\\r\\n\\r\\nblue\"",42,"6b64930925633c1499496f6c377b0ee3c671d898b45ea77d4397d49cb1a73fd3"⟩
  | "empty" => some ⟨.response,"\"HTTP/1.1 204 No Content\\r\\n\\r\\n\"",27,"f739eba80820ec25bbb9db86e267ce0988fcf5d2df378e9644591bd73f011e2f"⟩
  | _ => none

private def atSite (source : String) (site : Nat) (text : String) :=
  (SourceByteSpan.mk site (site + text.utf8ByteSize)).read source == some text

private def View.valid (v : View) (direction : Direction) (size : Nat) :=
  0 < v.headerEnd && v.headerEnd ≤ v.messageEnd && v.messageEnd ≤ size &&
  v.body.utf8ByteSize == v.messageEnd - v.headerEnd && !v.version.isEmpty &&
  match direction with
  | .request => !v.method.isEmpty && !v.target.isEmpty && v.status == 0
  | .response => v.method.isEmpty && v.target.isEmpty && 100 ≤ v.status && v.status ≤ 599

private def validateRun (t : Run) (source : String) : Except Error Unit := do
  let f ← CheckedInput.require .differentMessage (frame t.name)
  if t.direction != f.direction || t.wireBytes != f.wireBytes || !atSite source t.sourceSite f.literal then throw .differentMessage
  if t.events != ["inspect","forward"] then throw .differentOccurrence
  if t.intermediaryDigest != f.digest || t.destinationDigest != f.digest then throw .differentWire
  if !t.intermediary.valid t.direction t.wireBytes || !t.destination.valid t.direction t.wireBytes then throw .invalidView

private def selected (r : Report) (source sr rr : String) (a : Review) : Except Error Run := do
  if r.format != "witness-go-http-interpretation/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope != ⟨"go",sr,"relay"⟩ then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  let runtimes := [r.go_sha256,r.python_sha256,r.dispatchRevision,r.requestReaderRevision,r.responseReaderRevision]
  if !runtimes.all SourceDigest.isSha256 || r.goVersion.isEmpty || r.goVersion != a.goVersion ||
      runtimes != [a.goRevision,a.pythonRevision,a.dispatchRevision,a.requestReaderRevision,a.responseReaderRevision] then throw .differentRuntime
  if r.entry != a.scope.callable || r.bindings != ["sample","inspect","deliver"] || r.inspectSite ≥ r.deliverSite ||
      !atSite source r.inspectSite "inspect(direction, wire)" || !atSite source r.deliverSite "deliver(direction, wire)" then throw .differentRelay
  for (role,expected) in [(a.deployment,"local-palette-route"),(a.intermediary,"Go net/http"),(a.destination,"CPython http")] do
    if (← CheckedInput.require .missingRoute role) != expected then throw .differentRoute
  if r.trials.map Run.name != ["read","write","color","empty"] then throw .differentInventory
  r.trials.forM fun t => validateRun t source
  let sample ← CheckedInput.require .missingSelection a.selected
  CheckedInput.lookupUnique .unknownSelection .duplicateSelection sample (r.trials.map fun t => (t.name,t))

def Run.pair (t : Run) (exceptional : Bool) : Pair View :=
  ⟨t.direction,true,exceptional,some t.intermediary,some t.destination⟩

def agreementRule : SourceInspection.Rule Report Review Error Run where
  inspect := selected
  meaning t := t.intermediary = t.destination
  decideMeaning _ := inferInstance

def boundaryRule : SourceInspection.Rule Report Review Error Run where
  inspect := selected
  meaning t := t.intermediary.headerEnd = t.destination.headerEnd ∧
    t.intermediary.messageEnd = t.wireBytes ∧ t.destination.messageEnd = t.wireBytes
  decideMeaning _ := inferInstance

def messageRule : SourceInspection.Rule Report Review Error (Pair View) where
  inspect r source sr rr a := do
    let t ← selected r source sr rr a
    if (← CheckedInput.require .missingClassification a.judgedDigest) != t.destinationDigest then throw .differentJudgedWire
    if (← CheckedInput.require .missingClassification a.inputClass) != "ordinary" then throw .differentClassification
    return t.pair false
  meaning := Pair.weakness
  decideMeaning _ := inferInstance

end CWE.HTTPInterpretation.Source
