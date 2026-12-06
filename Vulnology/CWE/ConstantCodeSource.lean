import Vulnology.Theories.Material
import Vulnology.CWE.LiteralCodeBoundary
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.LiteralDelivery.ConstantCode

open PythonSource.FunctionReceipt

structure Resource where
  name : String
  text : String
  bytes : Nat
  sha256 : String
  deriving Lean.FromJson

structure SinkEvent where
  sink : String
  control : List String
  submitted : String
  interpreted : String
  resource : Option Resource
  deriving Lean.FromJson

structure Trial where
  label : String
  sinkEvent : Option SinkEvent
  deriving Lean.FromJson

structure Report extends Header where
  mode : CodeBoundary
  domainRevision : String
  refused : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  domainRevision : String
  interpreterRevision : String
  resourceRevisions : List String
  intendedControl : Option (List String)
  upstream : Option String
  deriving Lean.FromJson

structure Input where
  report : Report
  domain : List String
  domainRevision : String

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | differentInterpreter | differentDomain | invalidDomain
  | unknownUpstream | wrongSource | incompleteTrials | failedRefusal | wrongSink | differentResource
  | unknownIntent | differentInterpretation | missingInvocation
  deriving DecidableEq

private def body (boundary : CodeBoundary) (label builder sink : String) :=
  match boundary with
  | .dynamic => "return " ++ sink ++ "(" ++ builder ++ ".Expression(body=" ++ builder ++ ".Constant(value=" ++ label ++ ")))"
  | .saved => "return " ++ sink ++ ".write_text(\"LABEL = \" + " ++ builder ++ "(" ++ label ++
      ") + \"\\n\", encoding=\"ascii\")"

private def hex (n digits : Nat) : String :=
  let raw := Nat.toDigitsCore 16 digits n []
  String.mk (List.replicate (digits - raw.length) '0' ++ raw)

/-- Canonical CPython ascii(str) spelling for strings of Unicode scalars. The
source checker compares this entire assignment with the module read from disk. -/
private def quoted (text : String) : String :=
  let chars := text.toList
  let quote := if chars.contains '\'' && !chars.contains '"' then '"' else '\''
  let encode (c : Char) : String :=
    if c == quote || c == '\\' then String.mk ['\\', c]
    else if c == '\t' then "\\t" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
    else if 32 ≤ c.toNat && c.toNat < 127 then String.singleton c
    else if c.toNat < 256 then "\\x" ++ hex c.toNat 2
    else if c.toNat < 65536 then "\\u" ++ hex c.toNat 4
    else "\\U" ++ hex c.toNat 8
  String.singleton quote ++ String.join (chars.map encode) ++ String.singleton quote

private def expectedControl : CodeBoundary → List String
  | .dynamic => ["Expression", "Constant"]
  | .saved => ["Module", "Assign:LABEL", "Constant"]

private def meaning : CodeBoundary → List String
  | .dynamic => ["return", "string constant"]
  | .saved => ["module assignment", "LABEL", "string constant"]

private def SinkEvent.check (event : SinkEvent) (boundary : CodeBoundary) (label : String) : Except Error Unit := do
  if event.control != expectedControl boundary then throw .wrongSink
  match boundary, event.resource with
  | .dynamic, none =>
    if event.sink != "builtins.eval" then throw .wrongSink
  | .saved, some file =>
    if event.sink != "pathlib.Path.write_text" then throw .wrongSink
    let text := "LABEL = " ++ quoted label ++ "\n"
    if file.name != "label_resource.py" || file.text != text || file.bytes != text.utf8ByteSize ||
        !SourceDigest.isSha256 file.sha256 then throw .differentResource
  | _, _ => throw .differentResource
  if event.submitted != label || event.interpreted != label then throw .differentInterpretation

def inspect (input : Input) (source sr rr : String) (a : Review) : Except Error CodeBatch := do
  let r := input.report
  (r.toHeader.check "witness-python-constant-code/1" source sr rr a.toApproval).mapError Error.header
  if r.python_sha256 != a.interpreterRevision then throw .differentInterpreter
  if !SourceDigest.isSha256 input.domainRevision || input.domainRevision != a.domainRevision ||
      input.domainRevision != r.domainRevision then throw .differentDomain
  let labels := input.domain
  if labels.isEmpty || labels.length > 8 || !labels.Nodup || labels.any (fun v => v.utf8ByteSize > 4096) ||
      labels.contains r.refused || r.refused != "off-list label" then throw .invalidDomain
  let upstream ← CheckedInput.require .unknownUpstream a.upstream
  if upstream.toList.all Char.isWhitespace then throw .unknownUpstream
  let [label,domain,builder,sink] := r.parameters | throw .wrongSource
  let text := "def " ++ r.entry ++ "(" ++ String.intercalate ", " r.parameters ++ "):\n    if " ++ label ++
    " not in " ++ domain ++ ":\n        return None\n    " ++ body r.mode label builder sink ++ "\n"
  if source != text then throw .wrongSource
  if r.trials.map Trial.label != labels ++ [r.refused] then throw .incompleteTrials
  let resources := r.trials.filterMap (fun t => do return (← (← t.sinkEvent).resource).sha256)
  if resources != a.resourceRevisions then throw .differentResource
  let intent ← CheckedInput.require .unknownIntent a.intendedControl
  if intent != meaning r.mode then throw .unknownIntent
  let mut observations := []
  for trial in r.trials do
    if trial.label == r.refused then
      if trial.sinkEvent.isSome then throw .failedRefusal
    else
      let event ← CheckedInput.require .missingInvocation trial.sinkEvent
      event.check r.mode trial.label
      let o : Observation .expression := ⟨trial.label, ⟨event.control, [event.submitted]⟩,
        ⟨meaning r.mode, [event.interpreted]⟩, ⟨intent, [trial.label]⟩⟩
      observations := o :: observations
  let rows := observations.reverse
  if h : rows.map Observation.input = labels ∧ ∀ o ∈ rows, o.preserves then
    return ⟨r.mode, labels, rows, h.1, h.2⟩
  throw .differentInterpretation

def rule (boundary : CodeBoundary) : SourceInspection.Rule Input Review Error CodeBatch where
  inspect := inspect
  meaning e := e.defended boundary
  decideMeaning e := decidable_of_iff (e.boundary = boundary) (e.defended_iff boundary).symm

end CWE.LiteralDelivery.ConstantCode
