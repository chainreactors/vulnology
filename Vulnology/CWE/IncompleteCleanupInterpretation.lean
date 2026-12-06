import Vulnology.CWE.IncompleteCleanupModel
import Vulnology.CWE.IncompleteCleanupOperations
import Vulnology.CWE.IncompleteCleanupRuntime

/-! Public interpretations consume complete sealed replays and return retained
diagnostics. All storage claims refer to the newest physical block in the
original boundary frame, never a later repair or a stale origin snapshot. -/
namespace CWE.IncompleteCleanupRuntime

structure Observation where
  frame : Frame
  boundary : Boundary
  backing : TypedResourceProtocol.Resource
  role : Role
  obligation : Obligation

def boundaryTrace (observation : Observation) : List Trace :=
  (observation.frame.after.state.trace.drop observation.boundary.started).take
    (observation.boundary.ended - observation.boundary.started)

/-- Only positively known primitive failures are inspectable incomplete work.
Unknown/unsupported execution never becomes a Boolean semantic conclusion. -/
private def knownEnd : Option Failure → Except Failure Unit
  | none => .ok ()
  | some .unterminated => .ok ()
  | some (.primitive .oversizedClear) => .ok ()
  | some (.primitive (.heap .released)) => .ok ()
  | some reason => .error reason

private def inspectBoundary (execution : ActualRun) (occurrence : Nat) : Except Failure Observation := do
  let frame ← CheckedInput.require .notCleanupBoundary execution.frames[occurrence]?
  let additions := frame.after.state.boundaries.drop frame.before.state.boundaries.length
  let boundary ← match additions with
    | [boundary] => pure boundary
    | _ => throw .notCleanupBoundary
  let _ ← knownEnd boundary.failure
  let role ← CheckedInput.require .unknownRole boundary.birth.declaration.role
  let obligation ← CheckedInput.require .unknownObligation boundary.birth.declaration.obligation
  let current ← CheckedInput.require .unknownBoundaryState
    (TypedResourceProtocol.lookupAddress frame.after.state.resource.heap.resources boundary.birth.pointer.address)
  if current.lifetime != boundary.birth.pointer.lifetime then throw .inconsistentBacking
  pure ⟨frame,boundary,current,role,obligation⟩

def erasedPrefix (pointer : Pointer) (extent : Nat) : List Trace → Nat
  | [] => 0
  | .completed actual (.erase .full) :: rest =>
      if actual = pointer then max extent (erasedPrefix pointer extent rest) else erasedPrefix pointer extent rest
  | .completed actual (.erase (.prefix count)) :: rest =>
      if actual = pointer then max count (erasedPrefix pointer extent rest) else erasedPrefix pointer extent rest
  | _ :: rest => erasedPrefix pointer extent rest

/-- Every actual use starts a new after-use cleanup obligation. Prior completed
cleanup stages after the latest use remain evidence across later retries. -/
def afterLastUse (pointer : Pointer) (events : List Trace) : List Trace :=
  events.foldl (fun retained event => match event with
    | .used actual _ _ => if actual = pointer then [] else retained ++ [event]
    | _ => retained ++ [event]) []
def actualErasurePrefix (observation : Observation) : Nat :=
  let pointer := observation.boundary.birth.pointer
  erasedPrefix pointer observation.backing.words.length
    (afterLastUse pointer observation.frame.after.state.trace)

/-- Required erasure needs an actual completed overwrite and its current
physical postcondition. Initially zero bytes alone do not certify that work. -/
def erased (observation : Observation) : Bool :=
  decide (observation.backing.words.length ≤ actualErasurePrefix observation) &&
    observation.backing.words.all (fun word => word == 0)
def completed (observation : Observation) : Bool :=
  match observation.obligation with
  | .erase => erased observation
  | .release => !observation.backing.live
  | .eraseAndRelease => erased observation && !observation.backing.live
def supporting (role : Role) : Prop := role = .temporary ∨ role = .supporting

private def literalView (execution : ActualRun) (occurrence : Nat) :
    Except Failure (SupportingResourceCleanup Pointer Nat) := do
  let observation ← inspectBoundary execution occurrence
  let pointer := observation.boundary.birth.pointer
  let boundary := observation.boundary.ended
  pure {
    before := Nat.lt
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans
    inScope := fun resource moment => resource = pointer ∧ moment = boundary
    temporaryOrSupporting := fun resource => resource = pointer ∧ supporting observation.role
    used := fun resource moment => ∃ index epoch,
      observation.frame.after.state.trace[moment]? = some (.used resource index epoch)
    cleanupDue := fun resource moment => resource = pointer ∧ moment = boundary
    /- inspectBoundary positively resolved physical backing in this exact
       frame. A dead lifetime can retain that backing; this is not liveness.
       Completion separately tests every independently required operation. -/
    remains := fun resource moment => resource = pointer ∧ moment = boundary
    completedAsRequired := fun resource moment =>
      if resource = pointer ∧ moment = boundary then some (completed observation) else none }

inductive CleanupStage where
  | erase | release
  deriving DecidableEq
structure Information where
  epoch : Nat
  index : Nat
  word : Int
  deriving DecidableEq

/-- Contents of a resource that was actually used, recorded by the successful
latest successful access's resource snapshot and actual occurrence. Reading one
field establishes resource use, not that every cell was read. Older use epochs
are not merged into a fresh duty, even if later values are numerically equal.
All sensitive contents of that used resource can still require removal. -/
def latestResourceUse (observation : Observation) : Option TypedResourceProtocol.AccessExecution :=
  (observation.frame.after.state.resource.heap.events.filterMap fun event => match event with
    | .access access =>
        if access.request.pointer = observation.boundary.birth.pointer then
          match access.outcome with
          | .value _ => some access
          | .undefined => none
        else none
    | _ => none).getLast?
def usedResourceCells (observation : Observation) : List Information :=
  match latestResourceUse observation with
  | none => []
  | some access => access.resource.words.zipIdx.map (fun cell => ⟨access.occurrence,cell.2,cell.1⟩)
def attemptedErasure (events : List Trace) : Bool :=
  events.any fun event => match event with | .stage (.erase _) => true | _ => false
def actualCleanupStage (events : List Trace) : Bool :=
  events.any fun event => match event with | .stage (.erase _) | .stage .release => true | _ => false
def releasedBeforeErasureFailure (observation : Observation) : Prop :=
  observation.boundary.failure = some (.primitive (.heap .released)) ∧
    (∃ mode rest, observation.boundary.pending = .erase mode :: rest) ∧
    .completed observation.boundary.birth.pointer .release ∈ boundaryTrace observation
def sensitivity (declaration : Declaration) (word : Int) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownSensitivity declaration.sensitivity
  CheckedInput.lookupUnique .unknownSensitivity .ambiguousSensitivity word entries

private def multistepView (execution : ActualRun) (occurrence : Nat) :
    Except Failure (MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information) := do
  let observation ← inspectBoundary execution occurrence
  let process ← CheckedInput.require .unknownProcess observation.boundary.birth.declaration.process
  let _ ← CheckedInput.require .unknownSensitivity observation.boundary.birth.declaration.sensitivity
  for cell in usedResourceCells observation do
    let _ ← sensitivity observation.boundary.birth.declaration cell.word
  let pointer := observation.boundary.birth.pointer
  let boundary := observation.boundary.ended
  let events := boundaryTrace observation
  let genuine := process = .eraseThenRelease ∧ observation.obligation = .eraseAndRelease
  pure {
    inScope := fun id => id = boundary ∧ genuine ∧ supporting observation.role ∧ actualCleanupStage events = true
    actualEnd := fun id resource moment => id = boundary ∧ resource = pointer ∧ moment = boundary
    stage := fun id _ => id = boundary ∧ genuine
    genuineStages := fun id first second => id = boundary ∧ genuine ∧ first = .erase ∧ second = .release
    crucial := fun id stage => id = boundary ∧ genuine ∧ stage = .erase
    omitted := fun id stage => id = boundary ∧ stage = .erase ∧ attemptedErasure events = false
    impossible := fun id stage => id = boundary ∧ stage = .erase ∧ releasedBeforeErasureFailure observation
    potentiallySensitive := fun information => sensitivity observation.boundary.birth.declaration information.word = .ok true
    mustRemove := fun id resource moment information =>
      id = boundary ∧ resource = pointer ∧ moment = boundary ∧ genuine ∧ information ∈ usedResourceCells observation
    remains := fun id resource moment information =>
      id = boundary ∧ resource = pointer ∧ moment = boundary ∧ information ∈ usedResourceCells observation ∧
        observation.backing.words[information.index]? = some information.word ∧
        actualErasurePrefix observation ≤ information.index }

inductive Inspection where
  | literal | multistep
  deriving DecidableEq
structure Diagnostic where
  inspection : Inspection
  occurrence : Nat
  reason : Failure
  deriving DecidableEq
private def recordInspection (inspection : Inspection) (occurrence : Nat)
    (result : Except Failure Value) (history : List Diagnostic) : Except Failure Value × List Diagnostic :=
  (result,match result with | .ok _ => history | .error reason => history ++ [⟨inspection,occurrence,reason⟩])

def observeLiteral (execution : ActualRun) (occurrence : Nat) (history : List Diagnostic) :
    Except Failure (SupportingResourceCleanup Pointer Nat) × List Diagnostic :=
  recordInspection .literal occurrence (literalView execution occurrence) history
def observeMultistep (execution : ActualRun) (occurrence : Nat) (history : List Diagnostic) :
    Except Failure (MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information) × List Diagnostic :=
  recordInspection .multistep occurrence (multistepView execution occurrence) history

end CWE.IncompleteCleanupRuntime
