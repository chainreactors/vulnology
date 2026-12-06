import Vulnology.Theories.Material
import Vulnology.CWE.FileOperandControl
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedAssessment

namespace CWE.FileOperandControl.Python

structure Sites where
  input : Nat
  name : Nat
  filename : Nat
  guard : Nat
  «open» : Nat
  read : Nat
  built : Nat
  deriving Lean.FromJson

structure ReadCall where
  site : Nat
  operand : String
  entry : Nat
  deriving Lean.FromJson, DecidableEq, BEq

structure Run where
  choice : String
  trace : List Nat
  calls : List ReadCall
  returned : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sites : Sites
  select : Bool
  perform : Bool
  files : List String
  contents : String
  runs : List Run
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  operationSite : Nat
  inputSite : Nat
  actor : String
  users : Option (List String)
  grants : Option (List (String × String))
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownInterpreter | differentSource | differentReport | differentScope | invalidSource
  | wrongOperation | wrongInput | invalidArchive | wrongComparison | unsupportedChoice | noInputContrast
  | differentTrace | differentCall | differentReturn | invalidActor | unknownUsers | unknownGrants
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool :=
  let s := r.sites
  let segments := [(0, r.entrySite, "def"), (r.entrySite, s.input, r.entry ++ "(root,"),
    (s.input, s.name, "label,select,perform):"), (s.name, s.filename, "name=label.lower()ifselectelse\"alpha\""),
    (s.filename, s.guard, "filename=name+\".txt\""), (s.guard, s.open, "ifperform:with"),
    (s.open, s.read, "open(root/filename,encoding=\"utf-8\")asstream:"), (s.read, s.built, "returnstream.read()")]
  segments.all (fun (i, j, code) => PythonSource.codeBetween source i j code) &&
    PythonSource.codeToEnd source s.built "returnfilename" &&
    [(r.entrySite, r.entry), (s.input, "label"), (s.name, "name"), (s.filename, "filename"),
     (s.guard, "if"), (s.open, "open"), (s.read, "return"), (s.built, "return")].all
      (fun (i, token) => SourceByteSpan.identifier source i token)

private def Run.read (run : Run) (r : Report) : Except Error (Option ReadCall) := do
  let s := r.sites
  let normalized := String.mk (run.choice.toList.map Char.toLower) ++ ".txt"
  if !(run.choice.toList.all fun c => c.toNat < 128) || !r.files.contains normalized then throw .unsupportedChoice
  let name := if r.select then normalized else "alpha.txt"
  if run.trace != [s.name, s.filename, s.guard, if r.perform then s.read else s.built] then throw .differentTrace
  let calls := if r.perform then [ReadCall.mk s.open name (r.files.idxOf name)] else []
  if run.calls != calls then throw .differentCall
  if run.returned != (if r.perform then r.contents else name) then throw .differentReturn
  return run.calls.head?

structure Evidence where
  actor : String
  user : Bool
  firstAllowed : Bool
  secondAllowed : Bool
  first : Option ReadCall
  second : Option ReadCall

abbrev Evidence.call (e : Evidence) (c : Bool) := if c then e.second else e.first
abbrev Evidence.uses (e : Evidence) (c : Bool) (p : String) (r : Nat) :=
  ∃ op, e.call c = some op ∧ op.operand = p ∧ op.entry = r

/-- A choice without an actual open event has no operand, even when a
filename was constructed and returned. All selected opens concern the
same operation in the same archive, with the actual descriptor identity. -/
abbrev Evidence.model (e : Evidence) : FileOperandControl Unit Bool Nat where
  reference := ⟨fun _ => True, fun c p => (e.call c).map ReadCall.operand = some p,
    e.uses, fun _ _ => True, e.uses⟩
  user _ := e.user = true
  canSupply _ c := (if c then e.secondAllowed else e.firstAllowed) = true
  operand c := (e.call c).map ReadCall.operand
  used := by
    intro c p selected
    cases h : e.call c with
    | none => simp [h] at selected
    | some op =>
      simp [h] at selected
      exact ⟨trivial, op.entry, op, h, selected, rfl⟩

abbrev Evidence.meaning (e : Evidence) := ExternalControlOfFileNameOrPath e.model

def Evidence.check (e : Evidence) : Bool :=
  e.user && e.firstAllowed && e.secondAllowed && match e.first, e.second with
    | some a, some b => decide (a.operand ≠ b.operand)
    | _, _ => false

private theorem correct (e : Evidence) : e.check = true ↔ e.meaning := by
  rcases e with ⟨actor, user, firstAllowed, secondAllowed, first, second⟩
  cases first <;> cases second <;> simp [Evidence.check, Evidence.meaning, ExternalControlOfFileNameOrPath,
    FileOperandControl.ControlAt, EffectiveChoice.Changes, Evidence.model, Evidence.call,
    Bool.exists_bool, and_comm, and_left_comm, and_assoc, ne_comm]

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-archive-operand/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .unknownInterpreter
  if !SourceDigest.isSha256 sr || sr != r.source_sha256 || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if !r.matchesSource source then throw .invalidSource
  if a.operationSite != r.sites.open then throw .wrongOperation
  if a.inputSite != r.sites.input then throw .wrongInput
  if r.files != ["alpha.txt", "beta.txt"] || r.contents != "catalogue entry\n" then throw .invalidArchive
  let [first, second] := r.runs | throw .wrongComparison
  let left ← first.read r
  let right ← second.read r
  if first.choice == second.choice then throw .noInputContrast
  if a.actor.isEmpty then throw .invalidActor
  let users ← CheckedInput.require .unknownUsers a.users
  let grants ← CheckedInput.require .unknownGrants a.grants
  return ⟨a.actor, users.contains a.actor, grants.contains (a.actor, first.choice),
    grants.contains (a.actor, second.choice), left, right⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.check

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔ inspect r source sr rr a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.FileOperandControl.Python
