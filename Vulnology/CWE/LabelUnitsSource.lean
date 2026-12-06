import Vulnology.Theories.Material
import Vulnology.CWE.NulRepresentation
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.NulRepresentation.Python
open PythonSource.FunctionReceipt

structure Plan where
  key : String
  scalars : List Nat
  capacity : Nat
  asText : Bool
  deriving Lean.FromJson, DecidableEq

structure Readout where
  storage : String
  length : Nat
  octets : List Nat
  deriving Lean.FromJson, DecidableEq

structure Trial extends Plan where
  calls : List Readout
  returned : Option Nat
  deriving Lean.FromJson

structure Report extends Header where
  driver : String
  engine : String
  query : String
  trials : List Trial
  deriving Lean.FromJson

structure SourceFormat where
  key : String
  scalars : List Nat
  producer : String
  encoding : Option String
  deriving Lean.FromJson

structure Receiver where
  key : String
  driver : String
  engine : String
  storage : String
  quantity : Option String
  nulRole : Option String
  deriving Lean.FromJson

structure Review extends Approval where
  pythonRevision : String
  selected : String
  sourceFormat : Option SourceFormat
  receiver : Option Receiver
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | interpreter | reader | query
  | inventory | transferred | storage | changedBytes | length | returned | unknownTrial
  | missingSource | differentSource | sourceEncoding | missingReceiver | differentReceiver | receiverMeaning
  deriving DecidableEq

private def scalars (s : String) := s.toList.map Char.toNat
private def plans : List Plan :=
  let plain := scalars "Cedar"
  let accented := scalars "Lumé"
  [⟨"plain-text",plain,5,true⟩,⟨"plain-blob",plain,5,false⟩,
   ⟨"unicode-text",accented,5,true⟩,⟨"unicode-blob",accented,5,false⟩,
   ⟨"short-capacity",accented,4,true⟩,⟨"embedded-data",[65,0,66],3,false⟩,
   ⟨"embedded-guard",[65,0,66],3,true⟩,⟨"leading-guard",[0,67],2,true⟩,
   ⟨"trailing-data",[67,0],2,false⟩,⟨"empty-text",[],0,true⟩]

private def Plan.bytes (p : Plan) : List Nat :=
  ((p.scalars.map Char.ofNat).flatMap String.utf8EncodeChar).map UInt8.toNat

private def Plan.quantity (p : Plan) := if p.asText then "Unicode scalars" else "octets"
private def Plan.storage (p : Plan) := if p.asText then "text" else "blob"
private def Plan.expected (p : Plan) := if p.asText then p.scalars.length else p.bytes.length

private def Trial.check (t : Trial) : Except Error Unit := do
  let p := t.toPlan
  let blocked := p.bytes.length > p.capacity || (p.asText && p.scalars.contains 0)
  if blocked then
    if !t.calls.isEmpty then throw .transferred
    if t.returned.isSome then throw .returned
  else
    let [c] := t.calls | throw .transferred
    if c.storage != p.storage then throw .storage
    if c.octets != p.bytes then throw .changedBytes
    if c.length != p.expected then throw .length
    if t.returned != some c.length then throw .returned

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  (r.toHeader.check "witness-python-label-units/1" source sr rr a.toApproval).mapError .header
  if r.python_sha256 != a.pythonRevision then throw .interpreter
  if !r.toHeader.matchesStatements source ["label","capacity","as_text","reader"] [
      (some r.bodySite,"    ","raw = label.encode(\"utf-8\")"),(none,"    ","if raw[capacity:]:"),
      (none,"        ","return None"),(none,"    ","if as_text:"),(none,"        ","if b\"\\x00\" in raw:"),
      (none,"            ","return None"),(none,"        ","return reader(label)"),(none,"    ","return reader(raw)")] then throw .source
  if r.engine.isEmpty || !SourceDigest.isSha256 r.driver then throw .reader
  if r.query != "SELECT typeof(?1), length(?1), hex(?1)" then throw .query
  if r.trials.map Trial.toPlan != plans then throw .inventory
  r.trials.forM Trial.check
  let t ← CheckedInput.require .unknownTrial (r.trials.find? (fun v => v.key == a.selected))
  let fromFormat ← CheckedInput.require .missingSource a.sourceFormat
  if fromFormat.key != a.selected || fromFormat.scalars != t.scalars || fromFormat.producer != "Python str" then throw .differentSource
  if fromFormat.encoding != some "UTF-8" then throw .sourceEncoding
  let receiver ← CheckedInput.require .missingReceiver a.receiver
  if receiver.key != a.selected || receiver.driver != r.driver || receiver.engine != r.engine ||
      receiver.storage != t.toPlan.storage then throw .differentReceiver
  if receiver.quantity != some t.toPlan.quantity ||
      receiver.nulRole != some (if t.asText then "length terminator" else "counted data") then throw .receiverMeaning
  let position := t.scalars.findIdx? (· == 0)
  let crossed := !t.calls.isEmpty
  return ⟨("Python","UTF-8 label"),("SQLite",receiver.storage),t.scalars,position,crossed,
    crossed && t.asText && position.isSome,some t.toPlan.expected,t.returned⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning e := NullByteInteractionError e.model ()
  decideMeaning _ := inferInstance

end CWE.NulRepresentation.Python
