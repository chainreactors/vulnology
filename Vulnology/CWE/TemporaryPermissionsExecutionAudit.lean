import Vulnology.CWE.TemporaryPermissionsExecutionCore

/-! Closed redacted summaries reuse the existing append-only audit transport.
Raw frames retain original effects and failures; summary contains no filenames,
content values, raw requests or source operands. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

inductive ProspectiveSummary where
  | fileGrant (action : ModeAction) (intended : Bool)
  | exposure (exposure : TemporaryFileExposure ModeAction) (intended : Bool)
  | parentBlocked (probe : Probe) (reason : TemporaryPermissionsRuntime.Failure)
  deriving DecidableEq

def summarizeProspective : ProspectiveObservation → ProspectiveSummary
  | .fileGrant _ _ _ _ action intended => .fileGrant action intended
  | .exposure _ _ _ exposure intended => .exposure exposure intended
  | .parentBlocked _ probe reason => .parentBlocked probe reason

inductive SummaryEffect where
  | planned (observation : ProspectiveSummary)
  | attempt (kind : CommandKind)
  | created (modeOrigin : ModeOrigin)
  | opened (intent : OpenIntent)
  | read (origin : OperationOrigin)
  | listed (origin : OperationOrigin)
  | configured (action : ModeAction) (granted intended : Bool)
  | exposed (exposure : TemporaryFileExposure ModeAction) (intended : Bool)
  | blocked (probe : Probe) (reason : TemporaryPermissionsRuntime.Failure)
  | failed (reason : Failure)
  deriving DecidableEq

def summarizeEffect : Effect → SummaryEffect
  | .planned observation => .planned (summarizeProspective observation)
  | .attempt kind => .attempt kind
  | .created _ _ _ _ mode => .created mode.origin
  | .opened _ _ intent _ => .opened intent
  | .read origin _ => .read origin
  | .listed origin _ => .listed origin
  | .configured decision =>
      .configured decision.permission.action decision.permission.granted decision.intended
  | .exposed decision => .exposed decision.exposure decision.intended
  | .blocked probe reason => .blocked probe reason
  | .failed reason => .failed reason

structure Summary where
  outcome : Outcome
  effects : List SummaryEffect
  deriving DecidableEq

def summarize : Result → Summary
  | .rejected _ reason => ⟨.error reason, [.failed reason]⟩
  | .ran state outcome => ⟨outcome, state.frames.map fun frame => summarizeEffect frame.effect⟩

abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Result) (request : Request) (history : List Audit) :
    Result × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

theorem every_execution_retains_exact_arbitrary_prior_audit
    (operation : Request → Result) (request : Request) (history : List Audit) :
    (execute operation request history).2 =
      history ++ [⟨request.occurrence, summarize (operation request)⟩] := by
  rfl

end CWE.TemporaryFileExecution
