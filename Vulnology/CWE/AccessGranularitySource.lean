import Vulnology.Theories.Material
import Vulnology.CWE.AccessGranularityKey
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.GranularitySource

inductive Field where | actor | asset
  deriving DecidableEq, Lean.FromJson

abbrev Request := Nat × Nat

def key (fields : List Field) (r : Request) : List Nat :=
  fields.map fun field => match field with | .actor => r.1 | .asset => r.2

def decision (fields : List Field) (table : List (List Nat)) (r : Request) : Bool :=
  table.contains (key fields r)

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  sampleRevision : String
  entry : String
  entrySite : Nat
  parameters : List String
  returnSite : Nat
  tableSite : Nat
  fields : List Field
  decisions : Bool × Bool
  deriving Lean.FromJson

structure Sample where
  table : List (List Nat)
  grant : Request
  restrict : Request
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  sampleRevision : String
  reportRevision : String
  tableContract : String
  installed : Bool
  requiredSeparation : Bool
  protectsUntrustedRead : Bool
  deriving Lean.FromJson

inductive Error where
  | missingApproval | wrongFormat | missingInterpreter | differentSource | differentSample | differentReport
  | differentScope | unsupportedTable | invalidSource | invalidSample | differentDecisions | contradictoryRequirement
  deriving DecidableEq

private def Report.matches (r : Report) (source : String) : Bool := Id.run do
  let [table, actor, asset] := r.parameters | return false
  let names := r.entry :: r.parameters
  if r.parameters.eraseDups.length != 3 || names.contains "__builtins__" ||
      !names.all (fun n => SourceByteSpan.identifier n 0 n) || r.fields.length > 8 then return false
  let fields := r.fields.map fun f => match f with | .actor => actor | .asset => asset
  let elements := ",".intercalate fields
  let body := "return(" ++ elements
  let expected := match fields with
    | [] => [body ++ ")in"]
    | [_] => [body ++ ",)in"]
    | _ => [body ++ ")in", body ++ ",)in"]
  return PythonSource.codeBetween source 0 r.entrySite "def" &&
    PythonSource.codeBetween source r.entrySite r.returnSite (r.entry ++ "(" ++ ",".intercalate r.parameters ++ "):") &&
    expected.any (PythonSource.codeBetween source r.returnSite r.tableSite) &&
    PythonSource.codeToEnd source r.tableSite table &&
    [(r.entrySite, r.entry), (r.returnSite, "return"), (r.tableSite, table)].all
      (fun (pos, name) => SourceByteSpan.identifier source pos name)

private def Sample.valid (s : Sample) : Bool :=
  s.table.length ≤ 128 && s.table.all (fun row => row.length ≤ 8 && row.all (· ≤ 65535)) &&
    [s.grant.1, s.grant.2, s.restrict.1, s.restrict.2].all (· ≤ 65535)

structure Evidence where
  fields : List Field
  sample : Sample
  approval : Approval

def inspect (r : Report) (source : String) (s : Sample) (sr gr rr : String) (review : Option Approval) :
    Except Error Evidence := do
  let a ← CheckedInput.require .missingApproval review
  if r.format != "witness-python-access-granularity/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 gr || r.sampleRevision != gr || a.sampleRevision != gr then throw .differentSample
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if a.tableContract != "builtin-frozenset-of-integer-tuples/1" then throw .unsupportedTable
  if !r.matches source then throw .invalidSource
  if !s.valid then throw .invalidSample
  let allows := decision r.fields s.table
  if r.decisions != (allows s.grant, allows s.restrict) then throw .differentDecisions
  if a.requiredSeparation && s.grant == s.restrict then throw .contradictoryRequirement
  return ⟨r.fields, s, a⟩

def Evidence.model (e : Evidence) : AccessGranularity Request Unit (List Nat) :=
  let table := if e.approval.installed then some (fun k => k ∈ e.sample.table) else none
  keyedAccessPair (key e.fields) e.sample.grant e.sample.restrict table
    (e.approval.requiredSeparation = true) (e.approval.protectsUntrustedRead = true)

/-- Every realizable split of this pair admits a one-row Python table.
The row can be taken directly from the projected granted request. -/
theorem Evidence.singleton_table_exact (e : Evidence) :
    (∃ s, (AccessDistinction.pair e.sample.grant e.sample.restrict).RealizedBy (e.model.permits s)) ↔
      ∃ row, decision e.fields [row] e.sample.grant = true ∧ decision e.fields [row] e.sample.restrict = false := by
  rw [key_separates_iff e.model (key e.fields) rfl]
  constructor
  · intro different
    exact ⟨key e.fields e.sample.grant, by simp [decision], by simpa [decision, ne_comm] using different⟩
  · rintro ⟨row, yes, no⟩ same
    unfold decision at yes no
    rw [same] at yes
    exact Bool.noConfusion (yes.symm.trans no)

abbrev Evidence.violation (e : Evidence) :=
  InsufficientAccessControlGranularity e.model (AccessDistinction.pair e.sample.grant e.sample.restrict)

def check (e : Evidence) : Bool :=
  e.approval.installed && e.approval.requiredSeparation && e.approval.protectsUntrustedRead &&
    e.sample.grant != e.sample.restrict && key e.fields e.sample.grant == key e.fields e.sample.restrict

theorem correct (e : Evidence) : check e = true ↔ e.violation := by
  unfold Evidence.violation Evidence.model
  rw [keyed_access_pair_iff]
  cases h : e.approval.installed <;> simp [check, h, and_assoc]

def assess (r source s sr gr rr a) := (inspect r source s sr gr rr a).map check

theorem positive_iff (r source s sr gr rr a) : assess r source s sr gr rr a = .ok true ↔
    ∃ e, inspect r source s sr gr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source s sr gr rr a) : assess r source s sr gr rr a = .ok false ↔
    ∃ e, inspect r source s sr gr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source s sr gr rr a reason) : assess r source s sr gr rr a = .error reason ↔
    inspect r source s sr gr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.GranularitySource
