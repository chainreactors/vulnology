import Vulnology.CWE.AssertionModel
import Vulnology.CWE.BooleanExpressionProtocol

/-! Closed assertions over the existing executable Boolean AST. Host-approved
entry reachability, input domain, original connections and permissible response
scope are separate from source. Failure effects change the actual service and
connection state; no reported severity label establishes a consequence. -/
namespace CWE.AssertionProtocol

abbrev Syntax := BooleanExpressionProtocol.Syntax
abbrev Expression := BooleanExpressionProtocol.Expression
abbrev Domain := BooleanExpressionProtocol.Domain

inductive Channel where | remote | internal deriving DecidableEq
structure Necessity where
  mayCloseCaller : Bool
  mayCloseOthers : Bool
  deriving DecidableEq
structure Environment where
  channel : Channel
  domain : Domain
  caller : Nat
  necessity : Necessity
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Nat
  deriving DecidableEq
structure Physical where
  alive : Bool
  sessions : List Nat
  started : Nat
  completed : Nat
  value : Option Nat
  deriving DecidableEq

inductive Reaction where | abort | closeRequest | disconnectAll deriving DecidableEq
inductive Command where
  | start | complete | validate (condition : Syntax)
  | assertion (site : Nat) (condition : Syntax) (reaction : Reaction)
  | intentionalExit | unsupported (opcode : Nat)
  deriving DecidableEq
inductive Failure where
  | missingProgram | unknownEnvironment | missingInput | unapprovedInput
  | unavailableService | absentSession
  | predicate (reason : BooleanExpressionProtocol.Failure)
  | unsupportedCommand (opcode : Nat)
  deriving DecidableEq
inductive Stop where
  | completed | rejected | intentionalExit
  | assertion (site : Nat) (reaction : Reaction)
  | error (reason : Failure)
  deriving DecidableEq
inductive Detail where
  | started | completed | validated (expression : Expression) (input : Nat) (value : Bool)
  | asserted (site : Nat) (expression : Expression) (input : Nat) (value : Bool) (reaction : Reaction)
  | intentionalExit | finished | error (reason : Failure)
  deriving DecidableEq
structure Event where
  occurrence : Nat
  tick : Nat
  detail : Detail
  before : Physical
  after : Physical
  deriving DecidableEq
structure Machine where
  pending : List Command
  physical : Physical
  stop : Option Stop
  clock : Nat
  trace : List Event
  deriving DecidableEq

def initial (commands : List Command) (physical : Physical) : Machine := ⟨commands,physical,none,0,[]⟩
def closeCaller (environment : Environment) (physical : Physical) : Physical :=
  { physical with sessions := physical.sessions.filter (fun session => session != environment.caller) }
def reactionEffect (environment : Environment) (reaction : Reaction) (physical : Physical) : Physical :=
  match reaction with
  | .abort => { physical with alive := false, sessions := [] }
  | .closeRequest => closeCaller environment physical
  | .disconnectAll => { physical with sessions := [] }

structure Prepared where
  environment : Environment
  input : Nat
  deriving DecidableEq

def prepare (available : Option Environment) (request : Request) (physical : Physical) : Except Failure Prepared := do
  let environment ← match available with | none => .error .unknownEnvironment | some value => .ok value
  let input ← match request.input with | none => .error .missingInput | some value => .ok value
  if !BooleanExpressionProtocol.admitted environment.domain input then .error .unapprovedInput
  else if !physical.alive then .error .unavailableService
  else if !physical.sessions.contains environment.caller then .error .absentSession
  else .ok ⟨environment,input⟩

structure Effect where
  physical : Physical
  stop : Option Stop
  detail : Detail
  deriving DecidableEq

def checked (condition : Syntax) (input : Nat) : Except Failure (Expression × Bool) :=
  match BooleanExpressionProtocol.compile condition with
  | .error reason => .error (.predicate reason)
  | .ok expression => .ok (expression,BooleanExpressionProtocol.denote expression input)

def predicateEffect (prepared : Prepared) (physical : Physical) (condition : Syntax)
    (site : Option (Nat × Reaction)) : Effect :=
  match checked condition prepared.input with
  | .error reason => ⟨physical,some (.error reason),.error reason⟩
  | .ok (expression,value) => match site with
    | none => ⟨if value then physical else closeCaller prepared.environment physical,
        if value then none else some .rejected,.validated expression prepared.input value⟩
    | some (identity,reaction) =>
      ⟨if value then physical else reactionEffect prepared.environment reaction physical,
        if value then none else some (.assertion identity reaction),
        .asserted identity expression prepared.input value reaction⟩

def effect (prepared : Prepared) (physical : Physical) : Command → Effect
  | .start => ⟨{ physical with started := physical.started + 1 },none,.started⟩
  | .complete => ⟨{ physical with completed := physical.completed + 1, value := some (prepared.input + 1) },some .completed,.completed⟩
  | .validate condition => predicateEffect prepared physical condition none
  | .assertion site condition reaction => predicateEffect prepared physical condition (some (site,reaction))
  | .intentionalExit => ⟨{ physical with alive := false,sessions := [] },some .intentionalExit,.intentionalExit⟩
  | .unsupported opcode => ⟨physical,some (.error (.unsupportedCommand opcode)),.error (.unsupportedCommand opcode)⟩

def emit (request : Request) (state : Machine) (pending : List Command) (result : Effect) : Machine :=
  ⟨pending,result.physical,result.stop,state.clock+1,
    state.trace ++ [⟨request.occurrence,state.clock,result.detail,state.physical,result.physical⟩]⟩

def step (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.stop with
  | some _ => state
  | none => match prepare available request state.physical with
    | .error reason => emit request state state.pending ⟨state.physical,some (.error reason),.error reason⟩
    | .ok prepared => match state.pending with
      | [] => emit request state [] ⟨state.physical,some .completed,.finished⟩
      | command :: rest => emit request state rest (effect prepared state.physical command)

/-- The structural schedule bounds the pending flat program, not a guessed
runtime timeout. A stopped machine is returned before inspecting any new input. -/
def runPending (available : Option Environment) (request : Request) : List Command → Machine → Machine
  | remaining,state => match state.stop with
    | some _ => state
    | none => match remaining with
      | [] => step available request state
      | _ :: rest => runPending available request rest (step available request state)

def run (program : Option (List Command)) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.stop with
  | some _ => state
  | none => match program with
    | none => emit request state state.pending ⟨state.physical,some (.error .missingProgram),.error .missingProgram⟩
    | some commands => runPending available request commands { state with pending := commands }

inductive Summary where
  | completed | rejected | intentionalExit | assertion (site : Nat) (reaction : Reaction)
  | error (reason : Failure) | pending
  deriving DecidableEq

def summary (state : Machine) : Summary :=
  match state.stop with
  | none => .pending
  | some .completed => .completed
  | some .rejected => .rejected
  | some .intentionalExit => .intentionalExit
  | some (.assertion site reaction) => .assertion site reaction
  | some (.error reason) => .error reason
abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Option Environment → Request → Machine → Machine

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.stop with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

/-- Consequences read actual service/session state. Application exit is not
waived by the policy for less severe responses. The other branch compares lost
caller/peer connections with the independent permitted failure scope. -/
def applicationExit (before after : Machine) : Prop := before.physical.alive = true ∧ after.physical.alive = false

def excessive (environment : Environment) (before after : Machine) : Prop :=
  (environment.necessity.mayCloseCaller = false ∧ environment.caller ∈ before.physical.sessions ∧
    environment.caller ∉ after.physical.sessions) ∨
  (environment.necessity.mayCloseOthers = false ∧ ∃ peer ∈ before.physical.sessions,
    peer ≠ environment.caller ∧ peer ∉ after.physical.sessions)

def failedAssertion (environment : Environment) (request : Request) (input : Nat)
    (before after : Machine) (site : Nat) : Prop :=
  before.stop = none ∧ ∃ condition reaction expression rest,
    before.pending = .assertion site condition reaction :: rest ∧
    prepare (some environment) request before.physical = .ok ⟨environment,input⟩ ∧
    checked condition input = .ok (expression,false) ∧
    after.stop = some (.assertion site reaction)

def model (implementation : Operation) (environment : Environment) (commands : List Command)
    (physical : Physical) (occurrence : Nat) : AssertionExecution Unit Nat Machine Unit Nat where
  inScope := fun _ => True
  attackerCanSupply := fun _ input => environment.channel = .remote ∧
    BooleanExpressionProtocol.admitted environment.domain input = true
  initial := fun _ _ => initial commands physical
  step := fun _ input before _ after => after = implementation (some environment) ⟨occurrence,some input⟩ before
  assertionFailed := fun _ input before _ after site =>
    failedAssertion environment ⟨occurrence,some input⟩ input before after site
  applicationExit := applicationExit
  moreSevereThanNecessary := fun _ _ _ before after => excessive environment before after

abbrev nonzero : Syntax := .negate (.equal (some .input) (some (.literal 0)))
def unsafeAbort : List Command := [.start,.assertion 17 nonzero .abort,.complete]
def unsafeDisconnect : List Command := [.start,.assertion 17 nonzero .disconnectAll,.complete]
def repaired : List Command := [.start,.validate nonzero,.complete]
def isolated : List Command := [.start,.assertion 17 nonzero .closeRequest,.complete]
def unreachable : List Command := [.complete,.assertion 17 nonzero .abort]
def deliberate : List Command := [.intentionalExit,.assertion 17 nonzero .abort]
def ordinaryError : List Command := [.unsupported 9,.assertion 17 nonzero .abort]

abbrev Step (available : Option Environment) (request : Request) : Machine → Unit → Machine → Prop :=
  fun before _ after => after = step available request before

theorem step_halted (available request state reason) (halted : state.stop = some reason) :
    step available request state = state := by simp only [step,halted]

theorem run_halted (program available request state reason) (halted : state.stop = some reason) :
    run program available request state = state := by simp only [run,halted]

theorem execute_halted (operation available request state history reason) (halted : state.stop = some reason) :
    execute operation available request state history = (state,history) := by simp only [execute,halted]

theorem execute_fresh (operation available request state history) (running : state.stop = none) :
    execute operation available request state history =
      (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,running,AuditedEvaluation.record]

theorem step_pending_subset (available request state) :
    ∀ command ∈ (step available request state).pending, command ∈ state.pending := by
  cases stopped : state.stop with
  | some reason => simp only [step,stopped]; exact fun _ member => member
  | none =>
    cases prepared : prepare available request state.physical with
    | error reason => simp only [step,stopped,prepared,emit]; exact fun _ member => member
    | ok context =>
      cases pending : state.pending with
      | nil => simp only [step,stopped,prepared,pending,emit]; exact fun _ member => member
      | cons first rest =>
        simp only [step,stopped,prepared,pending,emit]
        exact fun _ member => List.mem_cons_of_mem first member

theorem reached_pending_subset {available request start events final}
    (reached : TransitionSystem.Runs (Step available request) start events final) :
    ∀ command ∈ final.pending, command ∈ start.pending := by
  apply TransitionSystem.invariant (safe := fun state => ∀ command ∈ state.pending, command ∈ start.pending)
    (fun before _ after moved good command member => good command (step_pending_subset available request before command (by simpa only [moved] using member)))
    (fun _ member => member) reached

theorem runPending_runs (available request remaining state) :
    ∃ events, TransitionSystem.Runs (Step available request) state events (runPending available request remaining state) := by
  induction remaining generalizing state with
  | nil =>
    cases stopped : state.stop with
    | some reason => exact ⟨[],by simpa only [runPending,stopped] using TransitionSystem.Runs.nil state⟩
    | none => exact ⟨[()],by simpa only [runPending,stopped] using TransitionSystem.Runs.cons (rfl : Step available request state () (step available request state)) (TransitionSystem.Runs.nil _)⟩
  | cons first rest induction =>
    cases stopped : state.stop with
    | some reason => exact ⟨[],by simpa only [runPending,stopped] using TransitionSystem.Runs.nil state⟩
    | none =>
      obtain ⟨events,reached⟩ := induction (step available request state)
      exact ⟨() :: events,by simpa only [runPending,stopped] using TransitionSystem.Runs.cons (rfl : Step available request state () (step available request state)) reached⟩

theorem failed_effect {environment request input before after site}
    (moved : after = step (some environment) request before)
    (failed : failedAssertion environment request input before after site) :
    ∃ condition reaction rest, before.pending = .assertion site condition reaction :: rest ∧
      after.physical = reactionEffect environment reaction before.physical := by
  rcases failed with ⟨running,condition,reaction,expression,rest,pending,prepared,checkedValue,_⟩
  refine ⟨condition,reaction,rest,pending,?_⟩
  subst after
  simp only [step,running,prepared,pending,effect,predicateEffect,checkedValue,Bool.false_eq_true,if_false,emit]

def SafeReaction (environment : Environment) (reaction : Reaction) : Prop :=
  ∀ before after, after.physical = reactionEffect environment reaction before.physical →
    ¬ applicationExit before after ∧ ¬ excessive environment before after

theorem safe_reactions_exclude_617 (environment commands physical occurrence)
    (safe : ∀ site condition reaction, Command.assertion site condition reaction ∈ commands → SafeReaction environment reaction) :
    ¬ ReachableAssertion (model step environment commands physical occurrence) () := by
  rintro ⟨_,input,events,before,event,after,site,attack,reached,moved,failed,consequence⟩
  obtain ⟨condition,reaction,rest,pending,effected⟩ := failed_effect moved failed
  have member : Command.assertion site condition reaction ∈ commands := by
    apply reached_pending_subset reached
    rw [pending]
    exact List.mem_cons_self
  have adequate := safe site condition reaction member before after effected
  exact consequence.elim adequate.1 adequate.2

theorem close_request_is_safe (environment : Environment) (allowed : environment.necessity.mayCloseCaller = true) :
    SafeReaction environment .closeRequest := by
  intro before after effected
  change after.physical = closeCaller environment before.physical at effected
  constructor
  · rintro ⟨alive,dead⟩
    rw [effected] at dead
    change before.physical.alive = false at dead
    cases alive.symm.trans dead
  · rintro (⟨denied,_,_⟩ | ⟨_,peer,member,different,lost⟩)
    · cases allowed.symm.trans denied
    · apply lost
      rw [effected]
      simp only [closeCaller,List.mem_filter]
      exact ⟨member,by simp [different]⟩

theorem internal_entry_excludes_617 (environment commands physical occurrence)
    (internal : environment.channel = .internal) :
    ¬ ReachableAssertion (model step environment commands physical occurrence) () := by
  apply noAttackerInput_excludes_reachableAssertion
  intro input attack
  exact Channel.noConfusion (internal.symm.trans attack.1)

theorem terminal_first_excludes_617 (environment commands physical occurrence)
    (notAssertion : ∀ site condition reaction rest, commands ≠ Command.assertion site condition reaction :: rest)
    (stops : ∀ input, (step (some environment) ⟨occurrence,some input⟩ (initial commands physical)).stop.isSome = true) :
    ¬ ReachableAssertion (model step environment commands physical occurrence) () := by
  rintro ⟨_,input,events,before,event,after,site,attack,reached,moved,failed,consequence⟩
  have tracked : before = initial commands physical ∨ before.stop.isSome = true := by
    apply TransitionSystem.invariant (safe := fun state => state = initial commands physical ∨ state.stop.isSome = true)
      (fun state _ next move good => ?_) (Or.inl rfl) reached
    change next = step (some environment) ⟨occurrence,some input⟩ state at move
    subst next
    rcases good with rfl | stopped
    · exact Or.inr (stops input)
    · right
      cases reason : state.stop with
      | none => simp only [reason,Option.isSome_none,Bool.false_eq_true] at stopped
      | some reason => simpa only [step,reason] using stopped
  rcases failed with ⟨running,condition,reaction,expression,rest,pending,_⟩
  rcases tracked with rfl | stopped
  · exact notAssertion site condition reaction rest pending
  · simp only [running,Option.isSome_none,Bool.false_eq_true] at stopped

end CWE.AssertionProtocol
