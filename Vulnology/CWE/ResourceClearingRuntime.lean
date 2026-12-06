import Vulnology.CWE.ResourceClearingModel
import Vulnology.Mod.TypedResourceProtocol
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.MemoryClearing

/-! A symbolic fixed-layout heap target. Allocation, release, lifetime ids,
address lookup and reads reuse TypedResourceProtocol. EStateM preserves partial
heap effects on failure; no second allocator or rollback interpreter is added.
Snapshots identify current physical storage, never arbitrary historical copies.
No compiler, C ABI, allocator-failure schedule or optimizer is inferred. -/
namespace CWE.ResourceClearingRuntime

abbrev Pointer := TypedResourceProtocol.Pointer
abbrev HeapResource := TypedResourceProtocol.Resource

inductive Failure where
  | unknownCommands | unknownPolicy | unknownActor | unknownPool | unknownFreshMemory
  | unknownSensitivity | ambiguousSensitivity | unknownAuthorization | ambiguousAuthorization
  | unknownHandle | ambiguousHandle | duplicateHandle | unknownOwner | ambiguousOwner
  | extentMismatch | oversizedPrefix | oversizedClear | inconsistentInPlace | unknownClearBehavior | denied
  | heap (reason : TypedResourceProtocol.Failure)
  | inconsistentHeapResult
  deriving DecidableEq

structure Policy where
  sensitivity : Option (List (Int × Bool))
  authorization : Option (List ((Nat × Int) × Bool))
  pool : Option Nat
  freshMemory : Option Int

inductive ClearMode where
  | full | firstCells (count : Nat) | pointerOnly | elided | unknown
  deriving DecidableEq
inductive ResizeAlgorithm where
  | movingRealloc | inPlaceRealloc | manual | clearThenCopy
  deriving DecidableEq
structure Program where
  resize : ResizeAlgorithm
  clear : ClearMode
  deny : Bool
  deriving DecidableEq

def secure : Program := ⟨.manual,.full,false⟩
def moving : Program := ⟨.movingRealloc,.full,false⟩
def inPlace : Program := ⟨.inPlaceRealloc,.full,false⟩

structure Snapshot where
  address : Nat
  lifetime : Nat
  extent : Nat
  actor : Nat
  words : List Int
  live : Bool
  heap : Bool
  deriving DecidableEq

def snapshot (actor : Nat) (resource : HeapResource) : Snapshot :=
  ⟨resource.address,resource.lifetime,resource.words.length,actor,resource.words,resource.live,
    decide (resource.originKind = .allocation)⟩
structure Call where
  occurrence : Nat
  original : Snapshot
  address : Nat
  extent : Nat
  deriving DecidableEq
structure Boundary where
  occurrence : Nat
  resource : Snapshot
  nextControl : Nat
  deriving DecidableEq
inductive Event where
  | acquired (resource : Snapshot)
  | realloc (call : Call)
  | cleared (lifetime address : Nat) (before after : List Int)
  | pointerCleared (handle : Nat)
  | aliased (source target : Nat)
  | released (boundary : Boundary)
  | resized (old replacement : Pointer) (algorithm : ResizeAlgorithm)
  | read (resource : Snapshot) (index : Nat) (value : Int)
  | failed (reason : Failure)
  deriving DecidableEq
structure Machine where
  heap : TypedResourceProtocol.State
  handles : List (Nat × Pointer)
  owners : List (Nat × Nat)
  trace : List Event

/-- Only dispatch owns error history; a heap action cannot reset it. -/
structure State extends Machine where
  errors : List Failure

abbrev initialMachine : Machine := ⟨TypedResourceProtocol.initial,[],[],[]⟩
abbrev initial : State := ⟨initialMachine,[]⟩
abbrev Action := EStateM Failure Machine

inductive Command where
  | acquire (handle : Nat) (actor : Option Nat) (address extent : Nat) (headWords : List Int)
  | alias (source target : Nat)
  | clear (handle : Nat)
  | release (handle : Nat)
  | resize (handle address extent : Nat)
  | read (handle index : Nat)
  deriving DecidableEq
structure Request where
  occurrence : Nat
  policy : Option Policy
  commands : Option (List Command)

/-- Explicitly known layouts and compatible field reads for this closed target. -/
def heapEnvironment : TypedResourceProtocol.Environment :=
  ⟨some (([1,2,3,4] : List Nat).map fun n => ⟨n,.structure,n,1⟩),
    some (([1,2,3,4] : List Nat).flatMap fun n => (List.range n).map fun i =>
      ⟨.structure 1,n,.structure 1,n,.field i⟩)⟩

def sensitivity (policy : Policy) (word : Int) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownSensitivity policy.sensitivity
  CheckedInput.lookupUnique .unknownSensitivity .ambiguousSensitivity word entries

def authorization (policy : Policy) (actor : Nat) (word : Int) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownAuthorization policy.authorization
  CheckedInput.lookupUnique .unknownAuthorization .ambiguousAuthorization (actor,word) entries

def validate (policy : Policy) (actor : Nat) (words : List Int) : Except Failure Unit := do
  for word in words do
    let _ ← sensitivity policy word
    let _ ← authorization policy actor word

def emit (event : Event) : Action Unit := do
  modify fun state => {state with trace := state.trace ++ [event]}

def held (handle : Nat) : Action Pointer := do
  let state ← get
  ofExcept (CheckedInput.lookupUnique .unknownHandle .ambiguousHandle handle state.handles)

def owner (pointer : Pointer) : Action Nat := do
  let state ← get
  ofExcept (CheckedInput.lookupUnique .unknownOwner .ambiguousOwner pointer.lifetime state.owners)

def resolve (pointer : Pointer) : Action HeapResource := do
  let state ← get
  match TypedResourceProtocol.resolve state.heap pointer with
  | .ok resource => pure resource
  | .error reason => throw (.heap reason)

def setHandle (handle : Nat) (pointer : Pointer) : Action Unit :=
  modify fun state => { state with
    handles := (handle,pointer) :: state.handles.filter (fun entry => entry.1 != handle) }

def allocate (actor address extent : Nat) (words : List Int) : Action Pointer := do
  let state ← get
  let actual := TypedResourceProtocol.allocate heapEnvironment state.heap
    ⟨address,.structure 1,extent,words⟩
  set {state with heap := actual.1}
  match actual.2 with
  | .originated pointer =>
      modify fun state => {state with owners := state.owners ++ [(pointer.lifetime,actor)]}
      let resource ← resolve pointer
      emit (.acquired (snapshot actor resource))
      pure pointer
  | .error reason => throw (.heap reason)
  | _ => throw .inconsistentHeapResult

/-- A released block's newest physical contents are authoritative. History
records of earlier lifetimes are never searched as current backing memory. -/
def backing (policy : Policy) (address extent : Nat) : Action (List Int) := do
  let state ← get
  match TypedResourceProtocol.lookupAddress state.heap.resources address with
  | some resource =>
      if resource.words.length ≠ extent then throw .extentMismatch
      pure resource.words
  | none =>
      let value ← ofExcept (CheckedInput.require .unknownFreshMemory policy.freshMemory)
      pure (List.replicate extent value)

def overwrite (resource : HeapResource) (count : Nat) : Action Unit := do
  let words := MemoryClearing.clearPrefix 0 count resource.words
  modify fun state => { state with
    heap := { state.heap with
      resources := TypedResourceProtocol.replaceResource state.heap.resources {resource with words := words} } }
  emit (.cleared resource.lifetime resource.address resource.words words)

def clear (mode : ClearMode) (policy : Policy) (handle : Nat) (pointer : Pointer) : Action Unit := do
  let resource ← resolve pointer
  let actor ← owner pointer
  let _ ← ofExcept (validate policy actor [0])
  match mode with
  | .unknown => throw .unknownClearBehavior
  | .pointerOnly =>
      modify fun state => {state with handles := state.handles.filter (fun entry => entry.1 != handle)}
      emit (.pointerCleared handle)
  | .elided => emit (.cleared resource.lifetime resource.address resource.words resource.words)
  | .full => overwrite resource resource.words.length
  | .firstCells count =>
      if resource.words.length < count then throw .oversizedClear
      overwrite resource count

/-- `available` distinguishes public pool release from a reserved in-place
lifetime replacement inside one primitive; both reuse the same real release. -/
def release (policy : Policy) (pointer : Pointer) (available : Bool) : Action Unit := do
  let resource ← resolve pointer
  let actor ← owner pointer
  let nextControl ← if available then
      ofExcept (CheckedInput.require .unknownPool policy.pool) else pure actor
  let _ ← ofExcept (validate policy nextControl resource.words)
  let state ← get
  let actual := TypedResourceProtocol.release state.heap pointer
  set {state with heap := actual.1}
  match actual.2 with
  | .released =>
      if available then
        let boundary : Boundary := ⟨state.trace.length,snapshot actor {resource with live := false},nextControl⟩
        emit (.released boundary)
  | .error reason => throw (.heap reason)
  | _ => throw .inconsistentHeapResult

def perform (program : Program) (policy : Policy) : Command → Action Unit
  | .acquire handle actor address extent headWords => do
      let actor ← ofExcept (CheckedInput.require .unknownActor actor)
      let state ← get
      if state.handles.any (fun entry => entry.1 == handle) then throw .duplicateHandle
      let layout ← match TypedResourceProtocol.layout heapEnvironment extent with
        | .ok layout => pure layout | .error reason => throw (.heap reason)
      if layout.cells < headWords.length then throw .oversizedPrefix
      let previous ← backing policy address layout.cells
      let words := headWords ++ previous.drop headWords.length
      let _ ← ofExcept (validate policy actor words)
      if program.deny then throw .denied
      let pointer ← allocate actor address extent words
      modify fun state => {state with handles := state.handles ++ [(handle,pointer)]}
  | .alias source target => do
      let pointer ← held source
      let state ← get
      if state.handles.any (fun entry => entry.1 == target) then throw .duplicateHandle
      modify fun state => {state with handles := state.handles ++ [(target,pointer)]}
      emit (.aliased source target)
  | .clear handle => do clear program.clear policy handle (← held handle)
  | .release handle => do release policy (← held handle) true
  | .resize handle address extent => do
      let original ← held handle
      let resource ← resolve original
      let actor ← owner original
      let layout ← match TypedResourceProtocol.layout heapEnvironment extent with
        | .ok layout => pure layout | .error reason => throw (.heap reason)
      let _ ← ofExcept (validate policy actor resource.words)
      let pool ← ofExcept (CheckedInput.require .unknownPool policy.pool)
      let _ ← ofExcept (validate policy pool resource.words)
      if program.resize = .inPlaceRealloc ∧ address ≠ original.address then throw .inconsistentInPlace
      let previous ← if program.resize = .inPlaceRealloc then do
          if layout.cells ≤ resource.words.length then pure (resource.words.take layout.cells)
          else
            let value ← ofExcept (CheckedInput.require .unknownFreshMemory policy.freshMemory)
            pure (resource.words ++ List.replicate (layout.cells-resource.words.length) value)
        else backing policy address layout.cells
      let _ ← ofExcept (validate policy actor previous)
      if program.deny then throw .denied
      if program.resize = .movingRealloc ∨ program.resize = .inPlaceRealloc then
        let state ← get
        emit (.realloc ⟨state.trace.length,snapshot actor resource,address,extent⟩)
      if program.resize = .clearThenCopy then clear program.clear policy handle original
      let source ← resolve original
      let words := source.words.take layout.cells ++ previous.drop source.words.length
      let replacement ← if program.resize = .inPlaceRealloc then do
          release policy original false
          allocate actor address extent words
        else allocate actor address extent words
      if program.resize = .manual then clear program.clear policy handle original
      if program.resize ≠ .inPlaceRealloc then release policy original true
      setHandle handle replacement
      emit (.resized original replacement program.resize)
  | .read handle index => do
      let pointer ← held handle
      let actor ← owner pointer
      let resource ← resolve pointer
      let _ ← ofExcept (validate policy actor resource.words)
      let state ← get
      let actual := TypedResourceProtocol.access heapEnvironment state.heap ⟨pointer,.field index⟩
      set {state with heap := actual.1}
      match actual.2 with
      | .accessed execution => match execution.outcome with
          | .value value => emit (.read (snapshot actor execution.resource) index value)
          | .undefined => throw (.heap .inconsistentOutcome)
      | .error reason => throw (.heap reason)
      | _ => throw .inconsistentHeapResult

def failure (state : State) (reason : Failure) : State :=
  {state with trace := state.trace ++ [.failed reason], errors := state.errors ++ [reason]}

def dispatch (program : Program) (policy : Policy) (state : State) (command : Command) : State × Option Failure :=
  match perform program policy command state.toMachine with
  | .ok _ actual => (⟨actual,state.errors⟩,none)
  | .error reason retained => (failure ⟨retained,state.errors⟩ reason,some reason)

def driveWith (operation : State → Command → State × Option Failure) (state : State) :
    List Command → State × Option Failure
  | [] => (state,none)
  | command :: rest =>
      let actual := operation state command
      match actual.2 with
      | some reason => (actual.1,some reason)
      | none => driveWith operation actual.1 rest

abbrev drive (program : Program) (policy : Policy) := driveWith (dispatch program policy)
structure Evaluation where
  state : State
  error : Option Failure

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CheckedInput.require Failure.unknownPolicy request.policy,
      CheckedInput.require Failure.unknownCommands request.commands with
  | .error reason, _ | _, .error reason => ⟨failure initial reason,some reason⟩
  | .ok policy, .ok commands =>
      let actual := drive program policy initial commands
      ⟨actual.1,actual.2⟩

abbrev Audit := AuditedEvaluation.Audit Evaluation
def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  AuditedEvaluation.record id request.occurrence (operation request) history

def referencePolicy : Policy :=
  ⟨some [(0,false),(7,true),(8,true),(9,false)],
    some (([0,1,2] : List Nat).flatMap fun actor => ([0,7,8,9] : List Int).map fun word =>
      ((actor,word),decide (word = 0 ∨ word = 9 ∨ actor = 1))),some 0,some 0⟩
def referenceRequest (commands : List Command) : Request := ⟨921,some referencePolicy,some commands⟩

def wordsAt (state : State) (address : Nat) : Option (List Int) :=
  (TypedResourceProtocol.lookupAddress state.heap.resources address).map TypedResourceProtocol.Resource.words

def readValues (state : State) : List Int := state.trace.filterMap fun event =>
  match event with | .read _ _ value => some value | _ => none

def calls (state : State) : List Call := state.trace.filterMap fun event =>
  match event with | .realloc call => some call | _ => none

def boundaries (state : State) : List Boundary := state.trace.filterMap fun event =>
  match event with | .released boundary => some boundary | _ => none

def pointer (address lifetime extent : Nat) : Pointer :=
  ⟨address,lifetime,⟨.structure 1,some extent⟩,none⟩

end CWE.ResourceClearingRuntime
