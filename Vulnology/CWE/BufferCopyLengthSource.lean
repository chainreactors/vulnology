import Vulnology.Theories.Material
import Vulnology.Theories.BufferCopySource
import Vulnology.CWE.BufferSourceIdentity
import Vulnology.CWE.IncorrectBufferLengthObservation
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.BufferCopyLengthSource

open BufferSource

abbrev Input := SourcePolicy.Invocation

inductive Side where
  | source | destination
  deriving DecidableEq

structure Buffer where
  identity : Identity
  extent : Nat
  deriving DecidableEq, Lean.FromJson

structure Approval where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  report : BufferCopySource.Report
  source : Buffer
  destination : Buffer
  intendedLength : Nat
  observation : String
  deriving DecidableEq, Lean.FromJson

/-- Actual source-level read/write prefix, independently bound to the original
pointer and selected access site. No transferred byte value is inferred. -/
structure Prefix where
  buffer : Identity
  start : Int
  count : Nat
  deriving DecidableEq, Lean.FromJson

structure Environment where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  loop : SourceByteSpan
  readSite : SourceByteSpan
  writeSite : SourceByteSpan
  sourcePointer : Option Pointer
  destinationPointer : Option Pointer
  length : Option Nat
  reads : Option Prefix
  writes : Option Prefix
  completed : Option Bool
  entered : Option Bool
  parametersStable : Option Bool
  indexProgression : Option Bool
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | buffer (reason : BufferSource.Mismatch)
  | unknownApproval | unknownEnvironment | emptyUsage
  | wrongApprovalFormat | wrongEnvironmentFormat | wrongApprovalScope | wrongEnvironmentScope
  | differentUsage | differentSource | differentLoop | differentReadSite | differentWriteSite | differentOccurrence
  | invalidBuffer | unsupportedExtent | inconsistentExtents | unsupportedObservation | unsupportedInteger
  | unknownSourcePointer | unknownDestinationPointer | unknownLength | unknownReads | unknownWrites
  | unknownParameters | unstableParameters | unknownIndexProgression | invalidIndexProgression
  | unknownCompletion | unknownEntry | notEntered | differentStart | inconsistentPrefix | inconsistentCompletion
  deriving DecidableEq

def Approval.read (approval : Approval) (input : Input) (source : BufferCopySource.Evidence) : Except Failure Unit := do
  if approval.format != "witness-buffer-copy-approval/1" then throw .wrongApprovalFormat
  if approval.scope != input.toScope then throw .wrongApprovalScope
  if input.usage.isEmpty then throw .emptyUsage
  if approval.usage != input.usage then throw .differentUsage
  if approval.report != source.report then throw .differentSource
  if approval.source.identity.buffer.isEmpty || approval.destination.identity.buffer.isEmpty then throw .invalidBuffer
  if approval.source.extent > 9223372036854775807 || approval.destination.extent > 9223372036854775807 then throw .unsupportedExtent
  if approval.source.identity == approval.destination.identity && approval.source.extent != approval.destination.extent then
    throw .inconsistentExtents
  if approval.intendedLength > 9223372036854775807 then throw .unsupportedInteger
  if approval.observation != "source-forward-byte-copy/1" then throw .unsupportedObservation

def Environment.read (environment : Environment) (input : Input) (source : BufferCopySource.Evidence) : Except Failure Unit := do
  if environment.format != "witness-buffer-copy-environment/1" then throw .wrongEnvironmentFormat
  if environment.scope != input.toScope then throw .wrongEnvironmentScope
  if environment.usage != input.usage then throw .differentUsage
  if environment.occurrence != input.occurrence then throw .differentOccurrence
  if environment.loop != source.report.loop then throw .differentLoop
  if environment.readSite != source.report.read.access then throw .differentReadSite
  if environment.writeSite != source.report.write.access then throw .differentWriteSite
  let entered ← CheckedInput.require .unknownEntry environment.entered
  if !entered then throw .notEntered
  -- Byte-pointer aliases or external writes can mutate source control storage.
  -- The observer must establish these invariants over the selected prefix;
  -- absence of a direct source assignment is not proof of their preservation.
  let parametersStable ← CheckedInput.require .unknownParameters environment.parametersStable
  if !parametersStable then throw .unstableParameters
  let indexProgression ← CheckedInput.require .unknownIndexProgression environment.indexProgression
  if !indexProgression then throw .invalidIndexProgression

def Prefix.read (receipt : Prefix) (pointer : Pointer) (approved : Buffer) : Except Failure Unit := do
  (sameBuffer approved.identity pointer.buffer).mapError Failure.buffer
  (sameBuffer approved.identity receipt.buffer).mapError Failure.buffer
  if receipt.start != pointer.offset then throw .differentStart
  if !SourceOperands.signed64 pointer.offset then throw .unsupportedInteger
  if receipt.count > 0 && !SourceOperands.signed64 (receipt.start + receipt.count - 1) then throw .unsupportedInteger

structure Evidence where
  source : BufferCopySource.Evidence
  approval : Approval
  environment : Environment
  requested : Nat
  reads : Prefix
  writes : Prefix
  readsWithin : reads.count ≤ requested
  writesWithin : writes.count ≤ requested

def inspect (report : BufferCopySource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Evidence := do
  let source ← (report.readSource input.toScope input.source).mapError Failure.source
  let approval ← CheckedInput.require .unknownApproval approval
  approval.read input source
  let environment ← CheckedInput.require .unknownEnvironment environment
  environment.read input source
  let sourcePointer ← CheckedInput.require .unknownSourcePointer environment.sourcePointer
  let destinationPointer ← CheckedInput.require .unknownDestinationPointer environment.destinationPointer
  let requested ← CheckedInput.require .unknownLength environment.length
  if requested > 9223372036854775807 then throw .unsupportedInteger
  let reads ← CheckedInput.require .unknownReads environment.reads
  let writes ← CheckedInput.require .unknownWrites environment.writes
  reads.read sourcePointer approval.source
  writes.read destinationPointer approval.destination
  let completed ← CheckedInput.require .unknownCompletion environment.completed
  if counts : reads.count ≤ requested ∧ writes.count ≤ reads.count ∧ reads.count ≤ writes.count + 1 then
    if completed then
      if reads.count != requested || writes.count != requested then throw .inconsistentCompletion
    else if writes.count >= requested then throw .inconsistentCompletion
    return ⟨source, approval, environment, requested, reads, writes, counts.1, Nat.le_trans counts.2.1 counts.1⟩
  else throw .inconsistentPrefix

def Evidence.observed (evidence : Evidence) (side : Side) : SequentialBufferAccess.Observation :=
  match side with
  | .source => ⟨evidence.approval.source.extent, evidence.reads.start, evidence.requested,
      evidence.reads.count, evidence.approval.intendedLength, false, evidence.readsWithin⟩
  | .destination => ⟨evidence.approval.destination.extent, evidence.writes.start, evidence.requested,
      evidence.writes.count, evidence.approval.intendedLength, true, evidence.writesWithin⟩

def assess (side : Side) (report : BufferCopySource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map (fun evidence => (evidence.observed side).violated)

def execute (side : Side) (report : BufferCopySource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess side report input approval environment) history

theorem positive_assessment_iff (side report input approval environment) :
    assess side report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        IncorrectBufferAccessLength (evidence.observed side).model () :=
  CheckedAssessment.positive_iff _ _ _ (fun evidence => (evidence.observed side).violated_iff)

theorem negative_assessment_iff (side report input approval environment) :
    assess side report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        ¬ IncorrectBufferAccessLength (evidence.observed side).model () :=
  CheckedAssessment.negative_iff _ _ _ (fun evidence => (evidence.observed side).violated_iff)

theorem assessment_preserves_exact_error (side report input approval environment reason) :
    assess side report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (side report input approval environment history) :
    (execute side report input approval environment history).2 =
      history ++ [⟨input.occurrence, assess side report input approval environment⟩] := rfl

end CWE.BufferCopyLengthSource
