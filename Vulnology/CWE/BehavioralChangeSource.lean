import Vulnology.Theories.Material
import Vulnology.CWE.BehavioralChange
import Vulnology.Theories.ConstantReturnSource
import Vulnology.Theories.SourcePolicy
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedAssessment

namespace CWE.BehavioralChange.Source

inductive Side where
  | before | after
  deriving DecidableEq

structure Deployment where
  scope : SourcePolicy.Scope
  version : String
  environment : String
  deriving DecidableEq, Lean.FromJson

structure Snapshot where
  deployment : Deployment
  source : String
  report : ConstantReturnSource.Report

def Snapshot.observe (snapshot : Snapshot) : Except ConstantReturnSource.Error String :=
  snapshot.report.observe snapshot.deployment.scope.language snapshot.deployment.scope.revision
    snapshot.deployment.scope.callable snapshot.source

structure Input where
  component : String
  partner : String
  before : Snapshot
  after : Snapshot

inductive Observation where
  | interaction | transition | knowledge | manageability
  deriving DecidableEq

inductive Binding where
  | component | partner | before | after
  deriving DecidableEq

inductive Failure where
  | source (side : Side) (reason : ConstantReturnSource.Error)
  | unknownReceipt
  | wrongFormat
  | wrongBinding (binding : Binding)
  | emptyIdentity (field : String)
  | unknownObservation (observation : Observation)
  deriving DecidableEq

/-- Independently approved evidence for this exact component pair and both
deployments. A known negative observation is distinct from an unavailable one.
The transition relates comparable uses of this interface; file existence and
different revision labels do not establish a deployment transition. -/
structure Receipt where
  format : String
  component : String
  partner : String
  before : Deployment
  after : Deployment
  interacting : Option Bool
  transitioned : Option Bool
  known : Option Bool
  manageable : Option Bool
  deriving Lean.FromJson

structure Approval where
  component : String
  partner : String
  before : Deployment
  after : Deployment
  interacting : Bool
  transitioned : Bool
  known : Bool
  manageable : Bool
  deriving DecidableEq

def Receipt.read (receipt : Receipt) (input : Input) : Except Failure Approval := do
  if receipt.format != "witness-behavioral-change/1" then throw .wrongFormat
  if receipt.component != input.component then throw (.wrongBinding .component)
  if receipt.partner != input.partner then throw (.wrongBinding .partner)
  if receipt.before != input.before.deployment then throw (.wrongBinding .before)
  if receipt.after != input.after.deployment then throw (.wrongBinding .after)
  if input.component.isEmpty then throw (.emptyIdentity "component")
  if input.partner.isEmpty then throw (.emptyIdentity "partner")
  if input.before.deployment.version.isEmpty then throw (.emptyIdentity "before-version")
  if input.after.deployment.version.isEmpty then throw (.emptyIdentity "after-version")
  if input.before.deployment.environment.isEmpty then throw (.emptyIdentity "before-environment")
  if input.after.deployment.environment.isEmpty then throw (.emptyIdentity "after-environment")
  let interacting ← CheckedInput.require (.unknownObservation .interaction) receipt.interacting
  let transitioned ← CheckedInput.require (.unknownObservation .transition) receipt.transitioned
  let known ← CheckedInput.require (.unknownObservation .knowledge) receipt.known
  let manageable ← CheckedInput.require (.unknownObservation .manageability) receipt.manageable
  return ⟨input.component, input.partner, input.before.deployment, input.after.deployment,
    interacting, transitioned, known, manageable⟩

def Input.approve (input : Input) (receipt : Option Receipt) : Except Failure Approval := do
  (← CheckedInput.require .unknownReceipt receipt).read input

theorem receipt_read_preserves_exact_bindings (receipt input approval)
    (approved : Receipt.read receipt input = .ok approval) :
    receipt.component = input.component ∧ receipt.partner = input.partner ∧
      receipt.before = input.before.deployment ∧ receipt.after = input.after.deployment := by
  by_cases format : receipt.format = "witness-behavioral-change/1" <;>
    by_cases component : receipt.component = input.component <;>
    by_cases partner : receipt.partner = input.partner <;>
    by_cases before : receipt.before = input.before.deployment <;>
    by_cases after : receipt.after = input.after.deployment <;>
    simp_all [Receipt.read, bind, Except.bind, pure, Except.pure]

structure Evidence where
  approval : Approval
  initial : String
  final : String
  deriving DecidableEq

def Evidence.model (evidence : Evidence) :
    BehavioralEvolution.Model Unit String Bool Unit String String String where
  inScope _ := True
  interacts _ entity partner _ := entity = evidence.approval.component ∧
    partner = evidence.approval.partner ∧ evidence.approval.interacting = true
  transitions _ entity before after := entity = evidence.approval.component ∧
    before = false ∧ after = true ∧ evidence.approval.transitioned = true
  version _ snapshot := if snapshot then evidence.approval.after.version else evidence.approval.before.version
  environment snapshot := if snapshot then evidence.approval.after.environment else evidence.approval.before.environment
  behavior _ entity snapshot _ outcome := entity = evidence.approval.component ∧
    outcome = (if snapshot then evidence.final else evidence.initial)
  knows _ _ _ _ _ _ _ := evidence.approval.known = true
  manages _ _ _ _ _ _ _ := evidence.approval.manageable = true

def Evidence.condition (evidence : Evidence) : Prop :=
  evidence.approval.component ≠ evidence.approval.partner ∧ evidence.approval.interacting = true ∧
    evidence.approval.transitioned = true ∧
    (evidence.approval.before.version ≠ evidence.approval.after.version ∨
      evidence.approval.before.environment ≠ evidence.approval.after.environment) ∧
    evidence.initial ≠ evidence.final ∧
    (evidence.approval.known ≠ true ∨ evidence.approval.manageable ≠ true)

instance (evidence : Evidence) : Decidable evidence.condition := by
  unfold Evidence.condition
  infer_instance

/-- Both complete original declarations are inspected before a negative
transition/interaction observation can exclude this instance. Source errors,
unknown observations and endpoint binding errors never become absent changes. -/
def inspect (input : Input) (receipt : Option Receipt) : Except Failure Evidence := do
  let initial ← input.before.observe.mapError (.source .before)
  let final ← input.after.observe.mapError (.source .after)
  let approval ← input.approve receipt
  return ⟨approval, initial, final⟩

def assess (input : Input) (receipt : Option Receipt) : Except Failure Bool :=
  (inspect input receipt).map fun evidence => decide evidence.condition

def execute (occurrence : Nat) (input : Input) (receipt : Option Receipt)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess input receipt) history

theorem evidence_violation_iff (evidence : Evidence) :
    BehavioralChangeInNewVersionOrEnvironment evidence.model () ↔ evidence.condition := by
  constructor
  · rintro ⟨_, entity, partner, before, after, scenario, outcome, distinct,
      ⟨rfl, rfl, interacting⟩, ⟨_, rfl, rfl, transitioned⟩, deployment, different, unhandled⟩
    have changed : BehaviorDifference.Changed
        (fun (_ : Unit) value => value = evidence.initial)
        (fun (_ : Unit) value => value = evidence.final) := by
      refine ⟨scenario, outcome, ?_⟩
      simpa [Evidence.model, BehaviorDifference.At] using different
    exact ⟨distinct, interacting, transitioned, deployment,
      (BehaviorDifference.singleton_change_iff _ _).mp changed, unhandled⟩
  · rintro ⟨distinct, interacting, transitioned, deployment, changed, unhandled⟩
    rcases (BehaviorDifference.singleton_change_iff _ _).mpr changed with ⟨scenario, outcome, different⟩
    refine ⟨True.intro, evidence.approval.component, evidence.approval.partner, false, true,
      scenario, outcome, distinct, ⟨rfl, rfl, interacting⟩, ⟨rfl, rfl, rfl, transitioned⟩,
      deployment, ?_, unhandled⟩
    simpa [Evidence.model, BehaviorDifference.At] using different

theorem positive_assessment_iff (input receipt) :
    assess input receipt = .ok true ↔ ∃ evidence, inspect input receipt = .ok evidence ∧
      BehavioralChangeInNewVersionOrEnvironment evidence.model () := by
  apply CheckedAssessment.positive_iff
  intro evidence
  simp [evidence_violation_iff]

theorem negative_assessment_iff (input receipt) :
    assess input receipt = .ok false ↔ ∃ evidence, inspect input receipt = .ok evidence ∧
      ¬ BehavioralChangeInNewVersionOrEnvironment evidence.model () := by
  apply CheckedAssessment.negative_iff
  intro evidence
  simp [evidence_violation_iff]

theorem assessment_preserves_exact_failure (input receipt reason) :
    assess input receipt = .error reason ↔ inspect input receipt = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem inspection_preserves_both_sources_and_approval (input receipt evidence)
    (inspected : inspect input receipt = .ok evidence) :
    input.before.observe = .ok evidence.initial ∧ input.after.observe = .ok evidence.final ∧
      input.approve receipt = .ok evidence.approval := by
  cases initial : input.before.observe <;> cases final : input.after.observe <;>
    cases approval : input.approve receipt <;>
    simp [inspect, initial, final, approval, bind, Except.bind, Except.mapError, pure, Except.pure] at inspected
  cases inspected
  exact ⟨rfl, rfl, rfl⟩

theorem all_assessments_preserve_history (occurrence input receipt history) :
    (execute occurrence input receipt history).2 = history ++ [⟨occurrence, assess input receipt⟩] := rfl

end CWE.BehavioralChange.Source
