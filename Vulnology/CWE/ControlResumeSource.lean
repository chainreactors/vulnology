import Vulnology.Theories.Material
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedAssessment

namespace CWE.ControlResume.Source

structure Sites where
  raised : Nat
  completed : Nat
  overrideReturn : Nat
  handler : Nat
  resumed : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  worker : String
  workerSite : Nat
  sites : Sites
  unusual : Bool
  override : Bool
  trace : List Nat
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  worker : String
  unusual : Bool
  override : Bool
  afterCompletion : Option (List Nat)
  afterError : Option (List Nat)
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentReplay | differentScope
  | differentRun | invalidSites | wrongTrace | wrongDestination | unknownPolicy | noApprovedDestination
  | unrelatedLocation (site : Nat)
  deriving DecidableEq

structure Evidence where
  worker : String
  cause : Trigger Unit
  destination : Nat
  approved : List Nat

def Evidence.observed (e : Evidence) : Observation String Unit Nat :=
  ⟨e.worker, e.cause, some e.destination, fun loc => ∃ n ∈ e.approved, loc = some n⟩

def Evidence.test (e : Evidence) : Bool := !(e.approved.contains e.destination)

theorem Evidence.correct (e : Evidence) : e.test = true ↔ IncorrectControlFlowScoping e.observed.model () := by
  rw [Observation.incorrect_iff]
  simp [Evidence.test, Evidence.observed]

private def Report.checkSites (r : Report) (source : String) : Bool :=
  let s := r.sites
  r.workerSite < s.raised && s.raised < s.completed && s.completed < s.overrideReturn &&
    s.overrideReturn < r.entrySite && r.entrySite < s.handler && s.handler < s.resumed &&
    SourceByteSpan.identifier source r.workerSite r.worker && SourceByteSpan.identifier source r.entrySite r.entry &&
    SourceByteSpan.identifier source s.raised "raise" &&
    [s.completed, s.overrideReturn, s.handler, s.resumed].all (fun site => SourceByteSpan.identifier source site "return")

def inspect (r : Report) (source sr rr : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-python-control-resume/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReplay
  if a.scope.language != "python" || a.scope.callable != r.entry || a.worker != r.worker then throw .differentScope
  if a.unusual != r.unusual || a.override != r.override then throw .differentRun
  if !r.checkSites source then throw .invalidSites
  let s := r.sites
  let trigger := if r.unusual then s.raised else s.completed
  let cleanup := if r.override then [s.overrideReturn] else []
  let dest ← CheckedInput.require .wrongTrace r.trace.getLast?
  if r.trace != [trigger] ++ cleanup ++ [dest] then throw .wrongTrace
  if dest != (if r.unusual && !r.override then s.handler else s.resumed) then throw .wrongDestination
  let approved ← CheckedInput.require .unknownPolicy (if r.unusual then a.afterError else a.afterCompletion)
  if approved.isEmpty then throw .noApprovedDestination
  for site in approved do
    if site != s.handler && site != s.resumed then throw (.unrelatedLocation site)
  return ⟨r.worker, if r.unusual then .detected () else .completed, dest, approved⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map Evidence.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ IncorrectControlFlowScoping e.observed.model () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ IncorrectControlFlowScoping e.observed.model () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ControlResume.Source
