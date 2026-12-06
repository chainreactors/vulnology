import Vulnology.CWE.BackupFileOperations

/-! Stop-on-first-failure execution and append-only redacted audit. Public
replay is closed over this canonical evaluate; callers cannot inject an
operation/handler or pre-populate a machine with fabricated copy receipts. -/
namespace CWE.BackupFileRuntime

structure Request where
  occurrence : Nat
  commands : Option (List Input)
  deriving DecidableEq

def fail (state : Machine) (reason : Failure) : Machine :=
  match state.failure with
  | some _ => state
  | none => {state with failure := some reason,trace := state.trace ++ [.error reason]}

def dispatch (context : Context) (index : Nat) : Input → Action Unit
  | .copy request => copy context index request
  | .list reference actor => listDirectory context index reference actor
  | .read reference actor => readBackup context index reference actor

/-- Pending is the exact suffix that was not attempted. The failed command is
already identified by its stage event, and no later command runs. -/
def runIndexed (context : Context) : List (Input × Nat) → Machine → Machine
  | [],state => state
  | (input,index) :: rest,state =>
      match state.failure with
      | some _ => state
      | none =>
          let staged := {state with
            pending := rest.map Prod.fst
            trace := state.trace ++ [.stage index input.kind]}
          match dispatch context index input staged with
          | .error reason retained => fail retained reason
          | .ok _ retained =>
              runIndexed context rest {retained with
                trace := retained.trace ++ [.completed index input.kind]}

def evaluate (available : Option Context) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none =>
      let attempted := {state with trace := state.trace ++ [.attempt request.occurrence]}
      match request.commands with
      | none => fail attempted .unknownCommands
      | some commands =>
          let staged := {attempted with pending := commands}
          match available with
          | none => fail staged .unknownContext
          | some context => runIndexed context commands.zipIdx staged

inductive SummaryAccess where
  | obtained | blocked (reason : FileInformationRuntime.Failure)
  deriving DecidableEq
def summarizeAccess : AccessOutcome → SummaryAccess
  | .obtained _ => .obtained | .blocked reason => .blocked reason
inductive SummaryEvent where
  | attempt | stage (kind : InputKind) | sourceRead (outcome : SummaryAccess)
  | copyCommitted | copyReady | directory (outcome : SummaryAccess)
  | content (outcome : SummaryAccess) | completed (kind : InputKind)
  | error (reason : Failure)
  deriving DecidableEq
def redact : Trace → SummaryEvent
  | .attempt _ => .attempt | .stage _ kind => .stage kind
  | .sourceRead _ _ _ outcome => .sourceRead (summarizeAccess outcome)
  | .copyCommitted _ _ _ => .copyCommitted | .copyReady _ _ => .copyReady
  | .directory _ receipt => .directory (summarizeAccess receipt.outcome)
  | .content _ receipt => .content (summarizeAccess receipt.outcome)
  | .completed _ kind => .completed kind | .error reason => .error reason
structure Summary where
  version : Nat
  copies : Nat
  pending : Nat
  failure : Option Failure
  trace : List SummaryEvent
  deriving DecidableEq
def summary (state : Machine) : Summary :=
  ⟨state.version,state.copies.length,state.pending.length,state.failure,state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary

/-- Canonical evaluation is deliberately not an operation parameter. -/
def execute (available : Option Context) (request : Request) (state : Machine) (history : List Audit) :
    Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (evaluate available request state) history

structure Invocation where
  available : Option Context
  request : Request
  deriving DecidableEq
structure Snapshot where
  state : Machine
  history : List Audit
  deriving DecidableEq
structure Frame where
  invocation : Invocation
  before : Snapshot
  after : Snapshot
  deriving DecidableEq

def replay : List Invocation → Snapshot → Snapshot × List Frame
  | [],snapshot => (snapshot,[])
  | invocation :: rest,snapshot =>
      let performed := execute invocation.available invocation.request snapshot.state snapshot.history
      let next : Snapshot := ⟨performed.1,performed.2⟩
      let (result,frames) := replay rest next
      (result,⟨invocation,snapshot,next⟩ :: frames)
structure ActualRun where
  initialStore : Store
  initialHistory : List Audit
  invocations : List Invocation
  result : Snapshot
  actual : (replay invocations ⟨initial initialStore,initialHistory⟩).1 = result

def capture (store : Store) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  ⟨store,history,invocations,(replay invocations ⟨initial store,history⟩).1,rfl⟩
def ActualRun.frames (execution : ActualRun) : List Frame :=
  (replay execution.invocations ⟨initial execution.initialStore,execution.initialHistory⟩).2

def Frame.events (frame : Frame) : List Trace :=
  frame.after.state.trace.drop frame.before.state.trace.length

end CWE.BackupFileRuntime
