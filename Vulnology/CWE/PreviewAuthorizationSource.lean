import Vulnology.Theories.Material
import Vulnology.CWE.AuthorizationAssessment
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.PythonSourceLayout
import Vulnology.Theories.CheckedAssessment

namespace CWE.PreviewAuthorization

open Authorization (Rule Criteria)

structure Invocation where
  reader : Nat
  document : Nat
  enabled : Bool
  deriving DecidableEq, Lean.FromJson

structure Sites where
  branch : Nat
  checkedReturn : Nat
  call : Nat
  denyReturn : Nat
  deriving Lean.FromJson

structure Completion where
  site : Nat
  decision : Bool
  deriving DecidableEq, Lean.FromJson

structure Callback extends Completion where
  reader : Nat
  document : Nat
  deriving Lean.FromJson

structure Report extends Invocation where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  grantsRevision : String
  entry : String
  entrySite : Nat
  parameters : List String
  sites : Sites
  calls : List Callback
  completion : Completion
  deriving Lean.FromJson

structure Approval extends Invocation where
  scope : SourcePolicy.Scope
  grantsRevision : String
  reportRevision : String
  criteria : Criteria
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentGrants | differentReport
  | differentInvocation | differentScope | invalidSource | invalidGrants | invalidIdentity | wrongCallCount
  | wrongCallSite | wrongOperands | wrongDecision | wrongCompletion | unknown (input : Authorization.Unknown)
  deriving DecidableEq

private def Report.checkSource (r : Report) (source : String) : Bool := Id.run do
  let [check, reader, doc, enabled] := r.parameters | return false
  let names := r.entry :: r.parameters
  if r.parameters.eraseDups.length != 4 || names.contains "__builtins__" ||
      !names.all (fun n => SourceByteSpan.identifier n 0 n) then return false
  let s := r.sites
  let parts := [(0, r.entrySite, "def"), (r.entrySite, s.branch, r.entry ++ "(" ++ String.intercalate "," r.parameters ++ "):"),
    (s.branch, s.checkedReturn, "if" ++ enabled ++ ":"), (s.checkedReturn, s.call, "return"),
    (s.call, s.denyReturn, check ++ "(" ++ reader ++ "," ++ doc ++ ")")]
  for (start, stop, expected) in parts do
    let some text := (SourceByteSpan.mk start stop).read source | return false
    if PythonSource.layout text != (expected, false) then return false
  let some tail := (SourceByteSpan.mk s.denyReturn source.utf8ByteSize).read source | return false
  return (PythonSource.layout tail).1 == "returnFalse" &&
    [(r.entrySite, r.entry), (s.branch, "if"), (s.checkedReturn, "return"), (s.call, check), (s.denyReturn, "return")].all
      (fun (site, name) => SourceByteSpan.identifier source site name)

private def Report.observe (r : Report) (grants : List (Nat × Nat)) :
    Except Error (Authorization.CheckRecord r.toInvocation) := do
  if r.reader > 65535 || r.document > 65535 then throw .invalidIdentity
  if grants.length > 128 || grants.eraseDups != grants || grants.any (fun (u, d) => u > 65535 || d > 65535) then
    throw .invalidGrants
  let configured := grants.contains (r.reader, r.document)
  let (decision, expected) ← match r.enabled, r.calls with
    | true, [call] => do
      if call.site != r.sites.call then throw .wrongCallSite
      if call.reader != r.reader || call.document != r.document then throw .wrongOperands
      if call.decision != configured then throw .wrongDecision
      pure (some call.decision, Completion.mk r.sites.checkedReturn call.decision)
    | false, [] => pure (none, Completion.mk r.sites.denyReturn false)
    | _, _ => throw .wrongCallCount
  if r.completion != expected then throw .wrongCompletion
  return ⟨configured, decision⟩

structure Evidence (q : Rule) where
  invocation : Invocation
  observation : Authorization.CheckRecord invocation
  criteria : Criteria
  answer : Bool
  evaluated : observation.evaluate q criteria = .ok answer

def inspect (q : Rule) (r : Report) (source : String) (grants : List (Nat × Nat)) (sr gr rr : String)
    (approval : Option Approval) : Except Error (Evidence q) := do
  if r.format != "witness-python-authorization-check/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if a.scope.revision != sr || r.source_sha256 != sr then throw .differentSource
  if a.grantsRevision != gr || r.grantsRevision != gr then throw .differentGrants
  if a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if a.toInvocation != r.toInvocation then throw .differentInvocation
  if !r.checkSource source then throw .invalidSource
  let o ← r.observe grants
  match h : o.evaluate q a.criteria with
  | .error why => throw (.unknown why)
  | .ok answer => return ⟨r.toInvocation, o, a.criteria, answer, h⟩

def assess (q r source grants sr gr rr a) := (inspect q r source grants sr gr rr a).map Evidence.answer

private theorem correct {q} (e : Evidence q) : e.answer = true ↔ e.observation.possibleViolation q e.criteria :=
  e.observation.possible_iff _ _ _ e.evaluated

theorem positive_iff (q r source grants sr gr rr a) : assess q r source grants sr gr rr a = .ok true ↔
    ∃ e, inspect q r source grants sr gr rr a = .ok e ∧ e.observation.possibleViolation q e.criteria :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (q r source grants sr gr rr a) : assess q r source grants sr gr rr a = .ok false ↔
    ∃ e, inspect q r source grants sr gr rr a = .ok e ∧ ¬ e.observation.possibleViolation q e.criteria :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (q r source grants sr gr rr a reason) : assess q r source grants sr gr rr a = .error reason ↔
    inspect q r source grants sr gr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PreviewAuthorization
