import Vulnology.CWE.IncompleteCleanupModel
import Vulnology.CWE.IncompleteCleanupOperations

/-! A finite host lifecycle over the existing typed heap. Source controls cleanup
instructions; the host independently declares role/obligations and ends use.
No source-supplied completion, sensitivity, use or deadline flag is accepted. -/
namespace CWE.IncompleteCleanupRuntime

abbrev Pointer := TypedResourceProtocol.Pointer
abbrev Erasure := IncompleteCleanupOperations.Erasure

inductive Role where
  | temporary | supporting | permanent
  deriving DecidableEq
inductive Obligation where
  | erase | release | eraseAndRelease
  deriving DecidableEq
inductive Process where
  | single | eraseThenRelease
  deriving DecidableEq
structure Declaration where
  role : Option Role
  obligation : Option Obligation
  process : Option Process
  sensitivity : Option (List (Int × Bool))
  deriving DecidableEq
structure Environment where
  declarations : Option (List (Nat × Declaration))
  deriving DecidableEq

inductive Step where
  | erase (mode : Erasure)
  | release | finish | unsupported
  deriving DecidableEq
structure Code where
  body : Option (List Step)
  deriving DecidableEq
inductive Input where
  | acquire (handle actor address extent : Nat) (words : List Int)
  | use (handle index : Nat)
  | endUse (handle : Nat)
  | unknownBoundary (handle : Nat)
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  deriving DecidableEq

inductive Failure where
  | unknownEnvironment | unknownDeclarations | unknownDeclaration | ambiguousDeclaration
  | unknownRole | unknownObligation | unknownProcess | unknownSensitivity | ambiguousSensitivity
  | unknownInput | unknownBoundary | unknownBody | unsupported | unterminated
  | duplicateHandle | unknownHandle | ambiguousHandle | unknownBirth | ambiguousBirth
  | notCleanupBoundary | unknownBoundaryState | inconsistentBacking
  | primitive (reason : ResourceClearingRuntime.Failure)
  deriving DecidableEq
structure Birth where
  handle : Nat
  pointer : Pointer
  declaration : Declaration
  created : Nat
  deriving DecidableEq
structure Boundary where
  birth : Birth
  started : Nat
  ended : Nat
  body : Option (List Step)
  pending : List Step
  failure : Option Failure
  deriving DecidableEq
inductive Trace where
  | attempt (occurrence : Nat)
  | acquired (birth : Birth)
  | used (pointer : Pointer) (index epoch : Nat)
  | started (pointer : Pointer)
  | stage (step : Step)
  | completed (pointer : Pointer) (step : Step)
  | ended (boundary : Boundary)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  resource : ResourceClearingRuntime.Machine
  births : List Birth
  boundaries : List Boundary
  pending : List Step
  failure : Option Failure
  trace : List Trace

abbrev initial : Machine := ⟨ResourceClearingRuntime.initialMachine,[],[],[],none,[]⟩
abbrev Action := EStateM Failure Machine

def emit (event : Trace) : Action Unit :=
  modify fun state => {state with trace := state.trace ++ [event]}

/-- Preserve every underlying heap/overwrite effect before propagating failure. -/
def primitive (operation : ResourceClearingRuntime.Action Value) : Action Value := do
  let state ← get
  match operation state.resource with
  | .ok value resource => set {state with resource := resource}; pure value
  | .error reason resource => set {state with resource := resource}; throw (.primitive reason)

def held (handle : Nat) : Action Pointer := do
  let state ← get
  ofExcept (CheckedInput.lookupUnique .unknownHandle .ambiguousHandle handle state.resource.handles)

def birth (pointer : Pointer) : Action Birth := do
  let state ← get
  ofExcept (CheckedInput.lookupUnique .unknownBirth .ambiguousBirth pointer.lifetime
    (state.births.map fun entry => (entry.pointer.lifetime,entry)))

def acquire (environment : Environment) (handle actor address extent : Nat) (words : List Int) : Action Unit := do
  let declarations ← ofExcept (CheckedInput.require .unknownDeclarations environment.declarations)
  let declaration ← ofExcept (CheckedInput.lookupUnique .unknownDeclaration .ambiguousDeclaration handle declarations)
  let _ ← ofExcept (CheckedInput.require .unknownRole declaration.role)
  let _ ← ofExcept (CheckedInput.require .unknownObligation declaration.obligation)
  let state ← get
  if state.resource.handles.any (fun entry => entry.1 == handle) then throw .duplicateHandle
  let pointer ← primitive (ResourceClearingRuntime.allocate actor address extent words)
  let state ← get
  let origin : Birth := ⟨handle,pointer,declaration,state.trace.length⟩
  set {state with
    resource := {state.resource with handles := state.resource.handles ++ [(handle,pointer)]}
    births := state.births ++ [origin]}
  emit (.acquired origin)

def use (handle index : Nat) : Action Unit := do
  let pointer ← held handle
  let access ← primitive (IncompleteCleanupOperations.read pointer index)
  emit (.used pointer index access.occurrence)

/-- Cleanup instructions operate on the actual current live lifetime. -/
def step (pointer : Pointer) : Step → Action Unit
  | .erase mode => primitive (IncompleteCleanupOperations.erase pointer mode)
  | .release => primitive (IncompleteCleanupOperations.release pointer)
  | .finish => pure ()
  | .unsupported => throw .unsupported

/-- Dispatch alone owns the first error and its ordered diagnostic. -/
def fail (state : Machine) (reason : Failure) : Machine :=
  match state.failure with
  | some _ => state
  | none => {state with failure := some reason,trace := state.trace ++ [.error reason]}

def runBody (pointer : Pointer) : List Step → Machine → Machine
  | [],state => fail state .unterminated
  | instruction :: rest,state =>
      let staged := {state with pending := instruction :: rest,trace := state.trace ++ [.stage instruction]}
      match step pointer instruction staged with
      | .error reason retained => fail retained reason
      | .ok _ retained =>
          let completed := {retained with pending := rest,trace := retained.trace ++ [.completed pointer instruction]}
          match instruction with
          | .finish => completed
          | _ => runBody pointer rest completed

/-- The host ends the scope independently of source success. Unknown source is
retained as an unassessable boundary, never converted to a completion result. -/
def endUse (code : Code) (handle : Nat) (state : Machine) : Machine :=
  match (show Action (Pointer × Birth) from do
    let pointer ← held handle
    let origin ← birth pointer
    pure (pointer,origin)) state with
  | .error reason retained => fail retained reason
  | .ok (pointer,origin) validated =>
      let started := {validated with pending := [],trace := validated.trace ++ [.started pointer]}
      let performed := match code.body with
        | none => fail started .unknownBody
        | some body => runBody pointer body started
      let boundary : Boundary := ⟨origin,state.trace.length,performed.trace.length,
        code.body,performed.pending,performed.failure⟩
      {performed with boundaries := performed.boundaries ++ [boundary],trace := performed.trace ++ [.ended boundary]}

def evaluate (code : Code) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none =>
      let attempted := {state with trace := state.trace ++ [.attempt request.occurrence]}
      match (show Except Failure (Environment × Input) from do
        let environment ← CheckedInput.require .unknownEnvironment available
        let input ← CheckedInput.require .unknownInput request.input
        pure (environment,input)) with
      | .error reason => fail attempted reason
      | .ok (environment,input) => match input with
        | .endUse handle => endUse code handle attempted
        | .unknownBoundary _ => fail attempted .unknownBoundary
        | .acquire handle actor address extent words =>
            match acquire environment handle actor address extent words attempted with
            | .ok _ result => result | .error reason retained => fail retained reason
        | .use handle index => match use handle index attempted with
            | .ok _ result => result | .error reason retained => fail retained reason

inductive SummaryEvent where
  | attempt | acquired | used (index : Nat) | started | stage (step : Step)
  | completed (step : Step) | ended (pending : Nat) | error (reason : Failure)
  deriving DecidableEq
def redact : Trace → SummaryEvent
  | .attempt _ => .attempt | .acquired _ => .acquired | .used _ index _ => .used index
  | .started _ => .started | .stage instruction => .stage instruction
  | .completed _ instruction => .completed instruction
  | .ended boundary => .ended boundary.pending.length | .error reason => .error reason
structure Summary where
  heapEvents : Nat
  boundaries : Nat
  pending : Nat
  failure : Option Failure
  trace : List SummaryEvent
  deriving DecidableEq
def summary (state : Machine) : Summary :=
  ⟨state.resource.heap.events.length,state.boundaries.length,state.pending.length,state.failure,state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary
abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)
def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

structure Invocation where
  code : Code
  available : Option Environment
  request : Request
  deriving DecidableEq
structure Snapshot where
  state : Machine
  history : List Audit
structure Frame where
  invocation : Invocation
  before : Snapshot
  after : Snapshot

def replay : List Invocation → Snapshot → Snapshot × List Frame
  | [],snapshot => (snapshot,[])
  | invocation :: rest,snapshot =>
      let performed := execute (evaluate invocation.code) invocation.available invocation.request snapshot.state snapshot.history
      let next : Snapshot := ⟨performed.1,performed.2⟩
      let (result,frames) := replay rest next
      (result,⟨invocation,snapshot,next⟩ :: frames)
structure ActualRun where
  initialHistory : List Audit
  invocations : List Invocation
  result : Snapshot
  actual : (replay invocations ⟨initial,initialHistory⟩).1 = result
def capture (history : List Audit) (invocations : List Invocation) : ActualRun :=
  ⟨history,invocations,(replay invocations ⟨initial,history⟩).1,rfl⟩
def ActualRun.frames (execution : ActualRun) : List Frame :=
  (replay execution.invocations ⟨initial,execution.initialHistory⟩).2

end CWE.IncompleteCleanupRuntime
