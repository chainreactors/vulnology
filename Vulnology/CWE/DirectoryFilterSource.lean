import Vulnology.Theories.Material
import Vulnology.CWE.DirectoryQuery
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.DirectoryQuery.Python
open PythonSource.FunctionReceipt

structure Deployment where
  reader : String
  configuration : String
  schema : String
  directory : String
  base : String
  scope : String
  deriving Lean.FromJson, DecidableEq

structure Entry where
  name : String
  edition : String
  deriving Lean.FromJson, DecidableEq

structure Trial where
  name : Option String
  wire : Option String
  decoded : Option Equality
  operation : Option String
  entries : List Entry
  evaluated : Nat
  deriving Lean.FromJson

structure Report extends Header, Deployment where
  trials : List Trial
  deriving Lean.FromJson

structure Origin where
  occurrence : Nat
  name : Option String
  external : Option Bool
  deriving Lean.FromJson

structure Review extends Approval where
  pythonRevision : String
  deployment : Option Deployment
  selected : Nat
  origin : Option Origin
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | source | pythonRuntime
  | missingDeployment | reader | directory | scope | inventory | wire | decoded | operation | entries
  | occurrence | missingOrigin | mismatchedOrigin | unknownOrigin
  deriving DecidableEq

private def publicEntries : List Entry :=
  [⟨"Juniper","edition-one"⟩,⟨"Juniper (North)","edition-two"⟩,⟨"Juniper North","edition-three"⟩]

private def inputs : List (Option String) :=
  [none,some ""] ++ publicEntries.map (some ∘ Entry.name) ++ [some "Juniper (South)"]

private def literal (value : String) : String :=
  "(cn=" ++ String.mk (value.toUTF8.data.toList.flatMap fun octet =>
    ['\\',(octet.toNat / 16).digitChar,(octet.toNat % 16).digitChar]) ++ ")"

private def Trial.value (t : Trial) : Option String := t.name.filter (fun s => !s.isEmpty)

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.wire != t.value.map literal then throw .wire
  if t.decoded != t.value.map (fun s => ⟨"cn",s⟩) then throw .decoded
  if t.operation != t.value.map (fun _ => "equality") ||
      t.evaluated != (if t.value.isSome then publicEntries.length + 1 else 0) then throw .operation
  if t.entries != publicEntries.filter (fun e => some e.name == t.value) then throw .entries

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  (r.toHeader.check "witness-python-directory-filter/1" source sr rr a.toApproval).mapError .header
  if r.python_sha256 != a.pythonRevision then throw .pythonRuntime
  if !r.toHeader.matchesStatements source ["name"] [
      (some r.bodySite,"    ","if name is None or name == \"\":"),
      (none,"        ","return None"),
      (none,"    ","literal = \"\".join(f\"\\\\{octet:02x}\" for octet in name.encode(\"utf-8\"))"),
      (none,"    ","return \"(cn=\" + literal + \")\"")] then throw .source
  let d ← CheckedInput.require .missingDeployment a.deployment
  if !SourceDigest.isSha256 d.reader || d.reader != r.reader then throw .reader
  if ![d.directory,d.schema,d.configuration].all SourceDigest.isSha256 ||
      (d.directory,d.schema,d.configuration) != (r.directory,r.schema,r.configuration) then throw .directory
  if (d.base,d.scope) != ("o=Editions","subtree") || (r.base,r.scope) != (d.base,d.scope) then throw .scope
  if r.trials.map Trial.name != inputs then throw .inventory
  r.trials.forM Trial.check
  let t ← CheckedInput.require .occurrence r.trials[a.selected]?
  let o ← CheckedInput.require .missingOrigin a.origin
  if o.occurrence != a.selected || o.name != t.name then throw .mismatchedOrigin
  let external ← CheckedInput.require .unknownOrigin o.external
  let special := t.value.any (fun s => s.toList.any (fun c => c == '(' || c == ')'))
  return ⟨external,special,t.wire.isSome,t.operation.isSome,t.value.map (fun s => ⟨"cn",s⟩),t.decoded⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect
  meaning e := LDAPInjection (e.query language) ()
  decideMeaning _ := inferInstance

end CWE.DirectoryQuery.Python
