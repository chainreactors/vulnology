import Vulnology.Theories.Material
import Vulnology.Theories.MemoryAccessSource
import Vulnology.CWE.BufferBoundaryRelations
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.BufferSourceIdentity

namespace CWE.BufferAccessSource

open BufferSource

abbrev Input := SourcePolicy.Invocation

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : MemoryAccessSource.Report
  buffer : Identity
  extent : Nat
  observation : String
  deriving DecidableEq, Lean.FromJson

/-- An independently observed byte access at the selected source site. This
does not assert a native return value or well-defined C++ execution after UB. -/
structure Event where
  buffer : Identity
  offset : Int
  operation : String
  value : Option Nat
  deriving DecidableEq, Lean.FromJson

structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  access : SourceByteSpan
  pointer : Option Pointer
  index : Option Int
  value : Option Nat
  event : Option Event
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : MemoryAccessSource.Error)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentAccess | differentOccurrence
  | invalidBuffer | unsupportedExtent | unsupportedObservation
  | unknownPointer | unknownIndex | unknownValue | unknownAccess
  | differentBuffer | differentLifetime | unsupportedInteger | invalidByte | unexpectedValue
  | differentOperation | differentOffset | differentValue | missingSourceValue
  deriving DecidableEq

def sameBuffer (expected actual : Identity) : Except Failure Unit :=
  (BufferSource.sameBuffer expected actual).mapError fun
    | .differentBuffer => .differentBuffer
    | .differentLifetime => .differentLifetime

def Approval.read (approval : Approval) (input : Input) (source : MemoryAccessSource.Evidence) : Except Failure Unit := do
  if approval.format != "witness-buffer-access-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.buffer.buffer.isEmpty then throw .invalidBuffer
  if approval.extent > 9223372036854775807 then throw .unsupportedExtent
  if approval.observation != "source-byte-access/1" then throw .unsupportedObservation

def Environment.read (environment : Environment) (input : Input) (source : MemoryAccessSource.Evidence) : Except Failure Unit := do
  if environment.format != "witness-buffer-access-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  if environment.access != source.report.access then throw .differentAccess

abbrev Term.value := SourceOperands.Term.value

structure Evidence where
  source : MemoryAccessSource.Evidence
  approval : Approval
  environment : Environment
  event : Event
  offset : Int
  deriving DecidableEq

/-- Both successful and negative assessments require a real matching access.
Unknown execution evidence cannot be replaced by a safe, empty trace. -/
def inspect (report : MemoryAccessSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.read input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  environment.read input source
  let pointer ← CheckedInput.require .unknownPointer environment.pointer
  sameBuffer approval.buffer pointer.buffer
  let index ← CheckedInput.require .unknownIndex environment.index
  if !MemoryAccessSource.signed64 pointer.offset || !MemoryAccessSource.signed64 index then throw .unsupportedInteger
  let offset := pointer.offset + Term.value index source.offset
  if !MemoryAccessSource.signed64 offset then throw .unsupportedInteger
  let event ← CheckedInput.require .unknownAccess environment.event
  sameBuffer approval.buffer event.buffer
  if event.operation != report.operation then throw .differentOperation
  if event.offset != offset then throw .differentOffset
  match source.operation with
  | .read => if environment.value.isSome || event.value.isSome then throw .unexpectedValue
  | .write =>
    let value ← CheckedInput.require .unknownValue environment.value
    if value > 255 then throw .invalidByte
    let term ← CheckedInput.require .missingSourceValue source.value
    let actual ← CheckedInput.require .unknownValue event.value
    if actual > 255 then throw .invalidByte
    if (actual : Int) != Term.value value term then throw .differentValue
  return ⟨source, approval, environment, event, offset⟩

/-- A single inspected event has one intended buffer. Its retained identity
and lifetime belong to the evidence; no fabricated default buffer is added. -/
def Evidence.model (evidence : Evidence) : BufferAccess Unit Unit where
  inScope _ := True
  extent _ := evidence.approval.extent
  reads _ _ offset := evidence.source.operation = .read ∧ offset = evidence.offset
  writes _ _ offset := evidence.source.operation = .write ∧ offset = evidence.offset

def Evidence.crossed (boundary : BufferBoundary) (evidence : Evidence) : Bool :=
  decide (boundary.crossed evidence.approval.extent evidence.offset)

theorem Evidence.crossed_iff (boundary : BufferBoundary) (evidence : Evidence) :
    evidence.crossed boundary = true ↔ boundary.Violation evidence.model () := by
  cases operation : evidence.source.operation <;>
    simp [Evidence.crossed, BufferBoundary.Violation, BufferAccess.touches, Evidence.model, operation]

def assess (boundary : BufferBoundary) (report : MemoryAccessSource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map (Evidence.crossed boundary)

def execute (boundary : BufferBoundary) (report : MemoryAccessSource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess boundary report input approval environment) history

theorem positive_assessment_iff (boundary report input approval environment) :
    assess boundary report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ boundary.Violation evidence.model () :=
  CheckedAssessment.positive_iff _ _ _ (Evidence.crossed_iff boundary)

theorem negative_assessment_iff (boundary report input approval environment) :
    assess boundary report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧ ¬ boundary.Violation evidence.model () :=
  CheckedAssessment.negative_iff _ _ _ (Evidence.crossed_iff boundary)

theorem assessment_preserves_exact_error (boundary report input approval environment reason) :
    assess boundary report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (boundary report input approval environment history) :
    (execute boundary report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess boundary report input approval environment⟩] := rfl

end CWE.BufferAccessSource
