import Vulnology.Theories.Material
import Vulnology.CWE.CWE695LowLevelFunctionality
import Vulnology.CWE.CallerSpecificationRequirement
import Vulnology.CWE.FunctionArgumentsSource

namespace CWE.LowLevelFunctionality.Source

abbrev Scope := SourcePolicy.Scope × String
abbrev Use := ProhibitedCode.Use Scope SourceByteSpan DirectCallSource.Function

structure Input where
  call : FunctionArgumentsSource.Input
  standard : CallerSpecification.Standard
  specification : String

/-- Reuse the exact call approval and normative requirement receipt. The
policy targets resolved declarations, not function names or risk labels. -/
structure Approval where
  call : FunctionArgumentsSource.Approval
  requirement : CallerSpecification.Requirement.Receipt
  lowLevel : Option Bool
  rules : List (DirectCallSource.Function × ProhibitedCode.Decision)
  deriving Lean.FromJson

inductive Failure where
  | call (reason : FunctionArgumentsSource.Failure)
  | requirement (reason : CallerSpecification.Requirement.Failure)
  | unknownApproval | unknownLowLevel
  | policy (reason : ProhibitedCode.Error DirectCallSource.Function)
  deriving DecidableEq

def Approval.policy (approval : Approval) : ProhibitedCode.Policy Scope DirectCallSource.Function :=
  ⟨(approval.call.scope, approval.call.usage), approval.rules⟩

def observedUse (call : FunctionArgumentsSource.Evidence) : Use :=
  ⟨(call.prepared.approval.scope, call.prepared.approval.usage),
    call.prepared.source.report.call, call.prepared.source.report.callee⟩

structure Evidence where
  call : FunctionArgumentsSource.Evidence
  approval : Approval
  required : Bool
  lowLevel : Bool
  decision : ProhibitedCode.Decision
  classified : approval.policy.decision (observedUse call) = .ok decision

def Evidence.model (evidence : Evidence) : CodeUseSpecification.Model Scope SourceByteSpan DirectCallSource.Function where
  policy := evidence.approval.policy
  uses := [observedUse evidence.call]
  standard := evidence.approval.requirement.standard
  required _ := evidence.required = true

def Evidence.isLowLevel (evidence : Evidence) (_ : Use) : Prop := evidence.lowLevel = true

def inspect (report : DirectCallSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option FunctionArgumentsSource.Environment) : Except Failure Evidence := do
  let approved ← CheckedInput.require .unknownApproval approval
  let call ← (FunctionArgumentsSource.inspect report input.call (some approved.call) environment).mapError Failure.call
  let required ← (approved.requirement.read input.call.toScope input.call.usage input.standard input.specification).mapError Failure.requirement
  let lowLevel ← CheckedInput.require .unknownLowLevel approved.lowLevel
  match classified : approved.policy.decision (observedUse call) with
  | .error reason => throw (.policy reason)
  | .ok decision => return ⟨call, approved, required, lowLevel, decision, classified⟩

def Evidence.violated (evidence : Evidence) : Bool :=
  evidence.required && evidence.lowLevel && decide (evidence.decision = .prohibited)

theorem inspection_retains_call_and_requirement (report input approval environment evidence)
    (inspected : inspect report input approval environment = .ok evidence) :
    ∃ approved, approval = some approved ∧ evidence.approval = approved ∧
      FunctionArgumentsSource.inspect report input.call (some approved.call) environment = .ok evidence.call ∧
      approved.requirement.read input.call.toScope input.call.usage input.standard input.specification = .ok evidence.required ∧
      approved.lowLevel = some evidence.lowLevel := by
  cases provided : approval <;> simp [inspect, provided, CheckedInput.require, bind, Except.bind] at inspected
  rename_i approved
  cases actual : FunctionArgumentsSource.inspect report input.call (some approved.call) environment <;>
    simp [actual, Except.mapError, Except.bind] at inspected
  rename_i call
  cases requirement : approved.requirement.read input.call.toScope input.call.usage input.standard input.specification <;>
    simp [requirement, Except.mapError, Except.bind] at inspected
  cases level : approved.lowLevel <;> simp [level, CheckedInput.require, Except.bind] at inspected
  split at inspected <;> simp [pure, Except.pure] at inspected
  cases inspected
  exact ⟨approved, rfl, rfl, actual, requirement, level⟩

theorem Evidence.violated_iff (evidence : Evidence) :
    evidence.violated = true ↔ UseOfLowLevelFunctionality evidence.model evidence.isLowLevel := by
  simp [Evidence.violated, UseOfLowLevelFunctionality, Evidence.model, Evidence.isLowLevel,
    evidence.classified, and_assoc]

def assess (report : DirectCallSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option FunctionArgumentsSource.Environment) : Except Failure Bool :=
  (inspect report input approval environment).map Evidence.violated

def execute (report : DirectCallSource.Report) (input : Input) (approval : Option Approval)
    (environment : Option FunctionArgumentsSource.Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.call.occurrence (assess report input approval environment) history

theorem positive_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔ ∃ evidence,
      inspect report input approval environment = .ok evidence ∧ UseOfLowLevelFunctionality evidence.model evidence.isLowLevel :=
  CheckedAssessment.positive_iff _ _ _ Evidence.violated_iff

theorem negative_assessment_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔ ∃ evidence,
      inspect report input approval environment = .ok evidence ∧ ¬ UseOfLowLevelFunctionality evidence.model evidence.isLowLevel :=
  CheckedAssessment.negative_iff _ _ _ Evidence.violated_iff

theorem assessment_preserves_exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem every_assessment_retains_history (report input approval environment history) :
    (execute report input approval environment history).2 =
      history ++ [⟨input.call.occurrence, assess report input approval environment⟩] := rfl

end CWE.LowLevelFunctionality.Source
