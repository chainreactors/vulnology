import Vulnology.Theories.Material
import Vulnology.CWE.PasswordAgingDecision
import Vulnology.CWE.PasswordAgingConfig
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.PasswordAgingSource

open PasswordAgingDecision (Rule Policy)

inductive Comparison where | atLeast | after

private def Comparison.parse : String → Option Comparison
  | ">=" => some .atLeast
  | ">" => some .after
  | _ => none

def Comparison.firstDue (op : Comparison) (days : Option Nat) : Option Nat :=
  days.map fun n => match op with | .atLeast => n | .after => n + 1

def Comparison.due (op : Comparison) (days : Option Nat) (age : Nat) : Bool :=
  days.any fun n => match op with | .atLeast => decide (n ≤ age) | .after => decide (n < age)

/-- Covers every natural day for the two admitted code shapes, including zero. -/
theorem firstDue_spec (op : Comparison) (days : Option Nat) (age : Nat) :
    op.due days age = true ↔ ∃ first, op.firstDue days = some first ∧ first ≤ age := by
  cases op <;> cases days <;> simp [Comparison.due, Comparison.firstDue] <;> omega

structure Decision where
  age : Nat
  due : Bool
  deriving BEq, Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  config_sha256 : String
  python : String
  python_sha256 : String
  configparser_sha256 : String
  entry : String
  entrySite : Nat
  lookupSite : Nat
  operator : String
  operatorSite : Nat
  «section» : String
  effective : String
  decisions : List Decision
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  configRevision : String
  reportRevision : String
  entry : String
  occurrence : Nat
  snapshot : Nat
  subject : Nat
  slot : Nat
  incarnation : Nat
  origin : String
  maximumDays : Option Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentConfig | differentReport
  | differentEntry | differentTarget | invalidSite | unsupportedComparison | wrongOrigin | wrongValue | wrongDecisions
  | configuration (reason : PasswordAgingConfig.Error)
  | protocol (reason : PasswordAgingProtocol.Failure)
  deriving DecidableEq

private def Report.comparison (r : Report) (source : String) : Except Error Comparison := do
  let op ← CheckedInput.require .unsupportedComparison (Comparison.parse r.operator)
  let stop := r.operatorSite + r.operator.length
  if !(r.entrySite < r.lookupSite && r.lookupSite < r.operatorSite) ||
      !SourceByteSpan.identifier source r.entrySite r.entry || !SourceByteSpan.identifier source r.lookupSite "get" ||
      (SourceByteSpan.mk r.operatorSite stop).read source != some r.operator ||
      (SourceByteSpan.mk stop (stop + 1)).read source == some "=" then throw .invalidSite
  return op

private def probes : Option Nat → List Nat
  | none => [0, 1]
  | some n => [0, n - 1, n, n + 1, n + 2].eraseDups

structure Evidence (rule : Rule) where
  policy : Policy
  answer : Bool
  checked : policy.evaluate rule = .ok answer

def inspect (rule : Rule) (r : Report) (source config sr cr rr : String)
    (approval : Option Approval) : Except Error (Evidence rule) := do
  if r.format != "witness-python-password-aging/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 || !SourceDigest.isSha256 r.configparser_sha256 then
    throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if a.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  if a.configRevision != cr || r.config_sha256 != cr then throw .differentConfig
  if a.reportRevision != rr then throw .differentReport
  if a.entry != r.entry then throw .differentEntry
  let target := s!"password/{a.subject}/{a.slot}/{a.incarnation}"
  if r.section != target then throw .differentTarget
  let op ← r.comparison source
  let effective ← (PasswordAgingConfig.resolve config target).mapError Error.configuration
  if effective.origin != a.origin then throw .wrongOrigin
  if effective.raw != r.effective then throw .wrongValue
  let expected := (probes effective.days).map fun age => Decision.mk age (op.due effective.days age)
  if expected != r.decisions then throw .wrongDecisions
  let request := PasswordAgingProtocol.Request.mk a.occurrence a.snapshot a.subject a.slot a.incarnation
  let p : Policy := ⟨request, op.firstDue effective.days, a.maximumDays⟩
  match h : p.evaluate rule with
  | .error reason => throw (.protocol reason)
  | .ok answer => return ⟨p, answer, h⟩

def assess (q r source config sr cr rr a) := (inspect q r source config sr cr rr a).map Evidence.answer

private theorem correct (q : Rule) (e : Evidence q) : e.answer = true ↔ q.meaning e.policy :=
  PasswordAgingDecision.evaluated_iff q e.policy e.answer e.checked

theorem positive_iff (q r source config sr cr rr a) : assess q r source config sr cr rr a = .ok true ↔
    ∃ e, inspect q r source config sr cr rr a = .ok e ∧ q.meaning e.policy :=
  CheckedAssessment.positive_iff _ _ _ (correct q)

theorem negative_iff (q r source config sr cr rr a) : assess q r source config sr cr rr a = .ok false ↔
    ∃ e, inspect q r source config sr cr rr a = .ok e ∧ ¬ q.meaning e.policy :=
  CheckedAssessment.negative_iff _ _ _ (correct q)

theorem error_iff (q r source config sr cr rr a reason) : assess q r source config sr cr rr a = .error reason ↔
    inspect q r source config sr cr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PasswordAgingSource
