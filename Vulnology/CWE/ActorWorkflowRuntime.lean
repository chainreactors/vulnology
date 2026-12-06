import Vulnology.CWE.ActorWorkflow
import Vulnology.CWE.ControlAuditRuntime

/-! Closed two-stage actor protocol with actual enforcement gates. The host owns
session/actor identity, complete sequence, deadline and interruption contract.
Pure candidate effects are installed only after enabled gates accept them.
No reported status establishes a stage, release, interruption or timely action. -/
namespace CWE.ActorWorkflowRuntime

inductive Stage where | identify | approve deriving DecidableEq
inductive Order where | identityFirst | approvalFirst deriving DecidableEq
structure Contract where
  order : Order
  deadline : Nat
  resumable : Bool
  deriving DecidableEq
structure Environment where
  session : Nat
  actor : Nat
  contract : Contract
  deriving DecidableEq
structure Gates where
  sequence : Bool
  completion : Bool
  interruption : Bool
  timeframe : Bool
  deriving DecidableEq
abbrev strict : Gates := ⟨true,true,true,true⟩
inductive Command where
  | perform (stage : Stage) | finish | pause | resume | cancel | advance (amount : Nat) | unsupported (opcode : Nat)
  deriving DecidableEq
structure Request where
  occurrence : Nat
  session : Option Nat
  actor : Option Nat
  command : Option Command
  deriving DecidableEq
inductive Phase where | active | paused | finished | expired | cancelled deriving DecidableEq
structure Physical where
  phase : Phase
  performed : List (Stage × Nat)
  now : Nat
  interruptions : Nat
  releasedAt : Option Nat
  grants : Nat
  deriving DecidableEq
abbrev initialPhysical : Physical := ⟨.active,[],0,0,none,0⟩
inductive Failure where
  | unknownEnvironment | unknownSession | unknownActor | unknownCommand
  | wrongSession | wrongActor | inactive | notPaused
  | wrongSequence | omittedRequired | forbiddenInterruption | late
  | unsupportedCommand (opcode : Nat)
  deriving DecidableEq
inductive Detail where
  | performed (stage : Stage) | released | paused | resumed | cancelled | advanced (amount : Nat)
  | error (reason : Failure)
  deriving DecidableEq
structure Event where
  request : Request
  detail : Detail
  before : Physical
  after : Physical
  deriving DecidableEq
structure Machine where
  physical : Physical
  failure : Option Failure
  trace : List Event
  deriving DecidableEq
abbrev initial : Machine := ⟨initialPhysical,none,[]⟩
def plan : Order → List Stage
  | .identityFirst => [.identify,.approve]
  | .approvalFirst => [.approve,.identify]
def stages (physical : Physical) : List Stage := physical.performed.map Prod.fst
/-- List.isPrefixOf checks the complete independent list, including length. -/
def sequenceCheck (contract : Contract) (physical : Physical) : Bool :=
  (stages physical).isPrefixOf (plan contract.order)
def completionCheck (contract : Contract) (physical : Physical) : Bool :=
  if physical.phase == .finished then stages physical == plan contract.order else true
def interruptionCheck (contract : Contract) (physical : Physical) : Bool :=
  contract.resumable || physical.interruptions == 0
def timeframeCheck (contract : Contract) (physical : Physical) : Bool :=
  physical.performed.all (fun entry => decide (entry.2 ≤ contract.deadline)) &&
  match physical.releasedAt with | none => true | some time => decide (time ≤ contract.deadline)
abbrev valid (contract : Contract) (physical : Physical) : Prop :=
  sequenceCheck contract physical = true ∧ completionCheck contract physical = true ∧
  interruptionCheck contract physical = true ∧ timeframeCheck contract physical = true

def inspect (gates : Gates) (contract : Contract) (physical : Physical) : Except Failure Unit :=
  if gates.sequence && !sequenceCheck contract physical then .error .wrongSequence
  else if gates.completion && !completionCheck contract physical then .error .omittedRequired
  else if gates.interruption && !interruptionCheck contract physical then .error .forbiddenInterruption
  else if gates.timeframe && !timeframeCheck contract physical then .error .late
  else .ok ()

structure Effect where
  physical : Physical
  detail : Detail
  deriving DecidableEq

def candidate (gates : Gates) (contract : Contract) (command : Command) (physical : Physical) : Except Failure Effect :=
  match command with
  | .unsupported opcode => .error (.unsupportedCommand opcode)
  | .resume =>
      if physical.phase == .paused then .ok ⟨{ physical with phase := .active },.resumed⟩ else .error .notPaused
  | .advance amount =>
      if physical.phase == .active || physical.phase == .paused then
        let now := physical.now + amount
        .ok ⟨{ physical with now := now, phase := if gates.timeframe && decide (contract.deadline < now) then .expired else physical.phase },.advanced amount⟩
      else .error .inactive
  | .cancel =>
      if physical.phase == .active || physical.phase == .paused then
        .ok ⟨{ physical with phase := .cancelled },.cancelled⟩ else .error .inactive
  | command =>
      if physical.phase != .active then .error .inactive
      else match command with
        | .perform stage => .ok ⟨{ physical with performed := physical.performed ++ [(stage,physical.now)] },.performed stage⟩
        | .finish => .ok ⟨{ physical with phase := .finished, releasedAt := some physical.now, grants := physical.grants + 1 },.released⟩
        | .pause => .ok ⟨{ physical with phase := .paused, interruptions := physical.interruptions + 1 },.paused⟩
        | _ => .error .inactive

def prepare (available : Option Environment) (request : Request) : Except Failure (Environment × Command) :=
  match available,request.session,request.actor,request.command with
  | none,_,_,_ => .error .unknownEnvironment
  | _,none,_,_ => .error .unknownSession
  | _,_,none,_ => .error .unknownActor
  | _,_,_,none => .error .unknownCommand
  | some environment,some session,some actor,some command =>
      if session != environment.session then .error .wrongSession
      else if actor != environment.actor then .error .wrongActor
      else .ok (environment,command)

def reject (request : Request) (state : Machine) (reason : Failure) : Machine :=
  { state with failure := some reason,trace := state.trace ++ [⟨request,.error reason,state.physical,state.physical⟩] }

def applyCommand (gates : Gates) (environment : Environment) (request : Request) (command : Command) (state : Machine) : Machine :=
  match candidate gates environment.contract command state.physical with
  | .error reason => reject request state reason
  | .ok effect => match inspect gates environment.contract effect.physical with
    | .error reason => reject request state reason
    | .ok () => ⟨effect.physical,none,state.trace ++ [⟨request,effect.detail,state.physical,effect.physical⟩]⟩

def step (gates : Gates) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none => match prepare available request with
    | .error reason => reject request state reason
    | .ok (environment,command) => applyCommand gates environment request command state

def run (operation : Option Environment → Request → Machine → Machine) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)

structure Summary where
  phase : Phase
  failure : Option Failure
  performed : Nat
  grants : Nat
  deriving DecidableEq
def summary (state : Machine) : Summary := ⟨state.physical.phase,state.failure,state.physical.performed.length,state.physical.grants⟩
abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Option Environment → Request → Machine → Machine

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

def model (operation : Operation) : ActorWorkflow Environment Machine Request Stage where
  inScope := fun _ => True
  required := fun environment stage => stage ∈ plan environment.contract.order
  initial := fun _ => initial
  step := fun environment before request after => after = operation (some environment) request before
  sameSessionActor := fun environment requests =>
    ∀ request ∈ requests, request.session = some environment.session ∧ request.actor = some environment.actor
  sequenceSatisfied := fun environment state => sequenceCheck environment.contract state.physical = true
  completionDue := fun _ state => state.physical.phase = .finished
  requiredPerformed := fun environment state => stages state.physical = plan environment.contract.order
  interruptionSatisfied := fun environment state => interruptionCheck environment.contract state.physical = true
  timeframeSatisfied := fun environment state => timeframeCheck environment.contract state.physical = true

abbrev Step (operation : Operation) (environment : Environment) : Machine → Request → Machine → Prop :=
  fun before request after => after = operation (some environment) request before

theorem run_runs (operation : Operation) (environment requests state) :
    TransitionSystem.Runs (Step operation environment) state requests (run operation (some environment) requests state) := by
  induction requests generalizing state with
  | nil => exact .nil _
  | cons request rest ih => exact .cons rfl (ih _)

theorem step_failed (gates available request state reason) (failed : state.failure = some reason) :
    step gates available request state = state := by simp only [step,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) :
    execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history =
      (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

theorem candidate_clock_monotone {gates contract command before result}
    (computed : candidate gates contract command before = .ok result) : before.now ≤ result.physical.now := by
  cases command <;> simp only [candidate] at computed
  all_goals first | cases computed | skip
  all_goals split at computed <;> simp_all
  all_goals cases computed; simp

theorem applyCommand_clock_monotone (gates environment request command state) :
    state.physical.now ≤ (applyCommand gates environment request command state).physical.now := by
  unfold applyCommand
  cases computed : candidate gates environment.contract command state.physical with
  | error reason => exact Nat.le_refl _
  | ok result =>
      simp only [computed]
      cases accepted : inspect gates environment.contract result.physical with
      | error reason => simp only [accepted]; exact Nat.le_refl _
      | ok resultUnit => cases resultUnit; simpa only [accepted] using candidate_clock_monotone computed

theorem step_clock_monotone (gates available request state) :
    state.physical.now ≤ (step gates available request state).physical.now := by
  unfold step
  cases state.failure with
  | some _ => exact Nat.le_refl _
  | none =>
      cases prepare available request with
      | error reason => exact Nat.le_refl _
      | ok result => exact applyCommand_clock_monotone _ _ _ _ _

theorem initial_valid (contract : Contract) : valid contract initialPhysical := by
  cases contract.order <;> simp [valid,sequenceCheck,completionCheck,interruptionCheck,timeframeCheck,initialPhysical,stages,plan]

theorem inspect_strict_valid {contract physical} (accepted : inspect strict contract physical = .ok ()) : valid contract physical := by
  unfold inspect strict at accepted
  cases sequence : sequenceCheck contract physical <;> cases completion : completionCheck contract physical <;>
    cases interruption : interruptionCheck contract physical <;> cases timeframe : timeframeCheck contract physical <;>
    simp_all [valid]

theorem strict_preserves_valid (available request state) (validBefore : ∀ environment, available = some environment → valid environment.contract state.physical) :
    ∀ environment, available = some environment → valid environment.contract (step strict available request state).physical := by
  intro environment known
  have before := validBefore environment known
  cases failed : state.failure with
  | some reason => simpa only [step,failed] using before
  | none =>
    cases prepared : prepare available request with
    | error reason => simpa only [step,failed,prepared,reject] using before
    | ok result =>
      rcases result with ⟨actual,command⟩
      have same : actual = environment := by
        subst available
        unfold prepare at prepared
        cases session : request.session <;> cases actor : request.actor <;> cases cmd : request.command <;>
          simp [session,actor,cmd] at prepared
        split at prepared <;> simp_all
        split at prepared <;> simp_all
      subst actual
      simp only [step,failed,prepared,applyCommand]
      cases computed : candidate strict environment.contract command state.physical with
      | error reason => simpa only [computed,reject] using before
      | ok effect =>
        simp only [computed]
        cases accepted : inspect strict environment.contract effect.physical with
        | error reason => simpa only [accepted,reject] using before
        | ok result => cases result; simpa only [accepted] using inspect_strict_valid accepted

theorem valid_implies_satisfied {operation : Operation} (environment state) (good : valid environment.contract state.physical) :
    WorkflowSatisfied (model operation) environment state := by
  rcases good with ⟨sequence,completion,interruption,timeframe⟩
  refine ⟨sequence,?_,interruption,timeframe⟩
  intro finished
  change state.physical.phase = .finished at finished
  change stages state.physical = plan environment.contract.order
  simpa [completionCheck,finished] using completion

theorem satisfied_implies_valid {operation : Operation} (environment state) (good : WorkflowSatisfied (model operation) environment state) :
    valid environment.contract state.physical := by
  rcases good with ⟨sequence,completion,interruption,timeframe⟩
  refine ⟨sequence,?_,interruption,timeframe⟩
  by_cases finished : state.physical.phase = .finished
  · simpa [completionCheck,finished] using completion finished
  · simp [completionCheck,finished]

theorem strict_no_841 : ¬ ImproperWorkflowEnforcement (model (step strict)) := by
  apply workflow_invariant_excludes_841
  · intro environment; exact valid_implies_satisfied environment initial (initial_valid _)
  · intro environment before request after moved satisfied
    have previous := satisfied_implies_valid environment before satisfied
    subst after
    exact valid_implies_satisfied environment _ (strict_preserves_valid (some environment) request before (by intro actual same; cases same; exact previous) environment rfl)

theorem violation_witness (operation : Operation) (environment requests)
    (same : ∀ request ∈ requests, request.session = some environment.session ∧ request.actor = some environment.actor)
    (bad : ¬ valid environment.contract (run operation (some environment) requests initial).physical) :
    ImproperWorkflowEnforcement (model operation) := by
  refine ⟨environment,requests,run operation (some environment) requests initial,.identify,.approve,
    trivial,?_,?_,by decide,same,run_runs _ _ _ _,?_⟩
  · change .identify ∈ plan environment.contract.order
    cases environment.contract.order <;> simp [plan]
  · change .approve ∈ plan environment.contract.order
    cases environment.contract.order <;> simp [plan]
  · exact fun good => bad (satisfied_implies_valid _ _ good)

theorem run_failed (gates available requests state reason) (failed : state.failure = some reason) :
    run (step gates) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,step_failed gates available request state reason failed] using ih

end CWE.ActorWorkflowRuntime
