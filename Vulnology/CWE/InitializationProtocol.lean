import Vulnology.CWE.ResourceInitialization
import Vulnology.Mod.TypedResourceProtocol

/-! Closed application initialization over the existing typed heap. Physical
words are explicit; raw residue and automatic defaults are not silently turned
into product initialization. Real stores replace the same heap resource, and
initialization evidence is indexed by its actual lifetime and cell. -/
namespace CWE.InitializationProtocol

open TypedResourceProtocol

structure CellRule where
  index : Nat
  expected : Int

structure Specification where
  id : Nat
  critical : Bool
  isVariable : Bool
  deadline : Nat
  automaticCompletes : Bool
  cells : List CellRule

inductive UninitializedBehavior where
  | indeterminate | ordinary | fault | undefined
  deriving DecidableEq

structure Environment where
  heap : TypedResourceProtocol.Environment
  specifications : Option (List Specification)
  uninitializedBehavior : Option UninitializedBehavior

inductive Creation where
  | raw | automatic
  deriving DecidableEq

structure CreateRequest where
  storage : OriginRequest
  specification : Nat
  creation : Creation

structure Object where
  pointer : Pointer
  specification : Nat
  occurrence : Nat
  creation : Creation

structure Target where
  lifetime : Nat
  cell : Option Nat
  deriving DecidableEq

inductive AssignmentKind where
  | automatic | explicit
  deriving DecidableEq

structure Assignment where
  occurrence : Nat
  lifetime : Nat
  index : Nat
  previous : Option Int
  value : Int
  kind : AssignmentKind

structure StoreRequest where
  pointer : Pointer
  command : Command
  value : Option Int

structure InitializerRequest where
  pointer : Pointer
  assignments : List (Command × Option Int)

structure Attempt where
  occurrence : Nat
  request : InitializerRequest

inductive Failure where
  | unknownHeap | unknownSpecifications | unknownSpecification | invalidSpecification
  | unknownObject | unknownRequirement | missingValue | inconsistentInitialization
  | unknownUninitializedBehavior | uninitializedGuard | incorrectInitialization
  | unknownObservation | inconsistentObservation
  | unexpectedCreationResult | unexpectedReadResult | unexpectedStoreResult | unexpectedReleaseResult
  | unexpectedInitializerResult
  | heap (reason : TypedResourceProtocol.Failure)
  deriving DecidableEq

inductive UseOutcome where
  | value (word : Int)
  | indeterminate (bits : Int)
  | fault | undefined
  deriving DecidableEq

structure Use where
  occurrence : Nat
  request : AccessRequest
  index : Nat
  core : AccessExecution
  outcome : UseOutcome

inductive AuditOutcome where
  | created (creation : Creation) | stored (index : Nat) | initialized
  | used (outcome : UseOutcome) | released
  | refused (reason : Failure)

structure Audit where
  occurrence : Nat
  lifetime : Option Nat
  outcome : AuditOutcome

structure State where
  heap : Option TypedResourceProtocol.State
  objects : List Object
  assignments : List Assignment
  attempts : List Attempt
  uses : List Use
  audit : List Audit

inductive Result where
  | created (pointer : Pointer)
  | stored (assignment : Assignment)
  | initialized (attempt : Attempt)
  | used (use : Use)
  | released
  | refused (reason : Failure)

abbrev initial : State := ⟨some TypedResourceProtocol.initial, [], [], [], [], []⟩
abbrev State.current (state : State) : Nat := state.audit.length

def record (state : State) (lifetime : Option Nat) (outcome : AuditOutcome) (result : Result) : State × Result :=
  ({ state with audit := state.audit ++ [⟨state.current, lifetime, outcome⟩] }, result)

def refuse (state : State) (lifetime : Option Nat) (reason : Failure) : State × Result :=
  record state lifetime (.refused reason) (.refused reason)

def lookupSpecification : List Specification → Nat → Option Specification
  | [], _ => none
  | specification :: rest, id =>
    if specification.id = id then some specification else lookupSpecification rest id

def specification (environment : Environment) (id : Nat) : Except Failure Specification :=
  match environment.specifications with
  | none => .error .unknownSpecifications
  | some specifications => match lookupSpecification specifications id with
    | none => .error .unknownSpecification
    | some specification => .ok specification

def lookupObject : List Object → Nat → Option Object
  | [], _ => none
  | object :: rest, lifetime =>
    if object.pointer.lifetime = lifetime then some object else lookupObject rest lifetime

def lookupRule : List CellRule → Nat → Option CellRule
  | [], _ => none
  | rule :: rest, index => if rule.index = index then some rule else lookupRule rest index

def lookupAssignment : List Assignment → Nat → Nat → Option Assignment
  | [], _, _ => none
  | assignment :: rest, lifetime, index =>
    if assignment.lifetime = lifetime ∧ assignment.index = index then some assignment
    else lookupAssignment rest lifetime index

def commandIndex : Command → Nat
  | .scalar => 0
  | .field index => index

def duplicateIndices : List Nat → Bool
  | [] => false
  | index :: rest => decide (index ∈ rest) || duplicateIndices rest

def validSpecification (specification : Specification) (words : List Int) : Bool :=
  !specification.cells.isEmpty && !duplicateIndices (specification.cells.map CellRule.index) &&
    specification.cells.all (fun rule => decide (rule.index < words.length))

def automaticAssignments (occurrence lifetime : Nat) : List Int → Nat → List Assignment
  | [], _ => []
  | word :: rest, index =>
    ⟨occurrence, lifetime, index, none, word, .automatic⟩ ::
      automaticAssignments occurrence lifetime rest (index + 1)

/-- The underlying origin really writes the explicitly supplied physical
payload. Automatic application completion requires separate approved metadata.
Neither raw zero bits nor an automatic origin tag establishes it by itself. -/
def create (environment : Environment) (state : State) (request : CreateRequest) : State × Result :=
  match state.heap with
  | none => refuse state none .unknownHeap
  | some heap => match specification environment request.specification with
    | .error reason => refuse state none reason
    | .ok settings =>
      if validSpecification settings request.storage.words = false then refuse state none .invalidSpecification
      else
        let result := match request.creation with
          | .raw => TypedResourceProtocol.allocate environment.heap heap request.storage
          | .automatic => TypedResourceProtocol.initializeResource environment.heap heap request.storage
        let next := { state with heap := some result.1 }
        match result.2 with
        | .originated pointer =>
          let object : Object := ⟨pointer, request.specification, state.current, request.creation⟩
          let assignments := if request.creation = .automatic ∧ settings.automaticCompletes = true
            then automaticAssignments state.current pointer.lifetime request.storage.words 0 ++ state.assignments
            else state.assignments
          record { next with objects := object :: state.objects, assignments := assignments }
            (some pointer.lifetime) (.created request.creation) (.created pointer)
        | .error reason => refuse next none (.heap reason)
        | _ => refuse next none .unexpectedCreationResult

def resolveTarget (environment : Environment) (state : State) (target : Target) :
    Except Failure (Object × Resource × Specification) := do
  let heap ← match state.heap with | none => .error .unknownHeap | some heap => .ok heap
  let object ← match lookupObject state.objects target.lifetime with
    | none => .error .unknownObject | some object => .ok object
  let resource ← match TypedResourceProtocol.resolve heap object.pointer with
    | .error reason => .error (.heap reason) | .ok resource => .ok resource
  let settings ← specification environment object.specification
  match target.cell with
  | none => pure (object, resource, settings)
  | some index => match resource.words[index]? with
    | none => .error (.heap .invalidField)
    | some _ => pure (object, resource, settings)

/-- A caller-supplied lifetime is never accepted as pointer resolution. Even
an empty initializer must refer to its real currently live storage instance. -/
def resolvePointer (environment : Environment) (state : State) (pointer : Pointer) :
    Except Failure (Object × Resource × Specification) := do
  let heap ← match state.heap with | none => .error .unknownHeap | some heap => .ok heap
  let resource ← match TypedResourceProtocol.resolve heap pointer with
    | .error reason => .error (.heap reason) | .ok resource => .ok resource
  let object ← match lookupObject state.objects resource.lifetime with
    | none => .error .unknownObject | some object => .ok object
  let settings ← specification environment object.specification
  pure (object, resource, settings)

/-- A complete canonical history makes absence of an application assignment
known uninitialized. A mismatching ledger is inconsistent evidence, not an
implicit initialized/uninitialized default. -/
def cellState (assignments : List Assignment) (resource : Resource) (index : Nat) : Except Failure InitializationState :=
  match resource.words[index]? with
  | none => .error (.heap .invalidField)
  | some word => match lookupAssignment assignments resource.lifetime index with
    | none => .ok .uninitialized
    | some assignment =>
      if assignment.value = word then .ok .initialized else .error .inconsistentInitialization

def allInitialized (assignments : List Assignment) (resource : Resource) : List CellRule → Except Failure Bool
  | [] => .ok true
  | rule :: rest => do
    let status ← cellState assignments resource rule.index
    let other ← allInitialized assignments resource rest
    pure (status == .initialized && other)

def initializationState (environment : Environment) (state : State) (target : Target) :
    Except Failure InitializationState := do
  let (_, resource, settings) ← resolveTarget environment state target
  match target.cell with
  | some index => cellState state.assignments resource index
  | none => do
    let complete ← allInitialized state.assignments resource settings.cells
    pure (if complete then .initialized else .uninitialized)

def approvedCells (assignments : List Assignment) (resource : Resource) : List CellRule → Except Failure Bool
  | [] => .ok true
  | rule :: rest => do
    let status ← cellState assignments resource rule.index
    let word ← match resource.words[rule.index]? with
      | none => .error (.heap .invalidField) | some word => .ok word
    let others ← approvedCells assignments resource rest
    pure (status == .initialized && word == rule.expected && others)

/-- Full target contract: actual completion and approved current values for
every required cell. It is independent of the weakness predicates. -/
def approved (environment : Environment) (state : State) (target : Target) : Except Failure Bool := do
  let (_, resource, settings) ← resolveTarget environment state target
  match target.cell with
  | none => approvedCells state.assignments resource settings.cells
  | some index => match lookupRule settings.cells index with
    | none => .error .unknownRequirement
    | some rule => approvedCells state.assignments resource [rule]

/-- Assignment changes the existing typed resource, rather than merely
emitting an initialized label. Bounds/type/lifetime checks reuse the core.
Unknown values never become zero; unrelated cells and histories are retained. -/
def store (environment : Environment) (state : State) (request : StoreRequest) : State × Result :=
  let failed := fun reason => refuse state (some request.pointer.lifetime) reason
  match state.heap with
  | none => failed .unknownHeap
  | some heap => match request.value with
    | none => failed .missingValue
    | some value => match TypedResourceProtocol.resolve heap request.pointer with
      | .error reason => failed (.heap reason)
      | .ok resource => match resolveTarget environment state ⟨resource.lifetime, some (commandIndex request.command)⟩ with
        | .error reason => failed reason
        | .ok _ => match TypedResourceProtocol.compatibility environment.heap resource request.pointer.view request.command with
          | .error reason => failed (.heap reason)
          | .ok false => failed (.heap .incompatibleType)
          | .ok true =>
            if request.pointer.cast.isSome ∧ TypedResourceProtocol.lookupCast heap.events request.pointer = false
              then failed (.heap .invalidCastOrigin)
            else
              let index := commandIndex request.command
              match resource.words[index]? with
              | none => failed (.heap .invalidField)
              | some previous =>
                let assignment : Assignment := ⟨state.current, resource.lifetime, index, some previous, value, .explicit⟩
                let updated := { resource with words := resource.words.set index value }
                let next := { state with
                  heap := some { heap with resources := replaceResource heap.resources updated }
                  assignments := assignment :: state.assignments }
                record next (some resource.lifetime) (.stored index) (.stored assignment)

def stores (environment : Environment) (state : State) (pointer : Pointer) :
    List (Command × Option Int) → State × Option Failure
  | [] => (state, none)
  | (command, value) :: rest =>
    let result := store environment state ⟨pointer, command, value⟩
    match result.2 with
    | .stored _ => stores environment result.1 pointer rest
    | .refused reason => (result.1, some reason)
    | _ => ((refuse result.1 (some pointer.lifetime) .unexpectedStoreResult).1, some .unexpectedStoreResult)

/-- A checked routine records completion only after the complete actual
post-state satisfies the approved contract. Failed stores keep their effects
and full diagnostic prefix; safe failure is not forged into completion. -/
def initializeWith (mode : Mode) (environment : Environment) (state : State)
    (request : InitializerRequest) : State × Result :=
  match resolvePointer environment state request.pointer with
  | .error reason => refuse state (some request.pointer.lifetime) reason
  | .ok _ =>
    let written := stores environment state request.pointer request.assignments
    match written.2 with
    | some reason => (written.1, .refused reason)
    | none => match approved environment written.1 ⟨request.pointer.lifetime, none⟩ with
      | .error reason => refuse written.1 (some request.pointer.lifetime) reason
      | .ok correct =>
        if mode = .checked ∧ correct = false then refuse written.1 (some request.pointer.lifetime) .incorrectInitialization
        else
          let attempt : Attempt := ⟨written.1.current, request⟩
          record { written.1 with attempts := written.1.attempts ++ [attempt] }
            (some request.pointer.lifetime) .initialized (.initialized attempt)

abbrev initializeResource := initializeWith .checked
abbrev uncheckedInitialize := initializeWith .unchecked

def chooseOutcome (status : InitializationState) (behavior : Option UninitializedBehavior)
    (word : Int) : Except Failure UseOutcome :=
  match status with
  | .initialized => .ok (.value word)
  | .uninitialized => match behavior with
    | none => .error .unknownUninitializedBehavior
    | some .ordinary => .ok (.value word)
    | some .indeterminate => .ok (.indeterminate word)
    | some .fault => .ok .fault
    | some .undefined => .ok .undefined

def readWith (mode : Mode) (environment : Environment) (state : State) (request : AccessRequest) : State × Result :=
  let failed := fun reason => refuse state (some request.pointer.lifetime) reason
  match state.heap with
  | none => failed .unknownHeap
  | some heap =>
    let index := commandIndex request.command
    let target : Target := ⟨request.pointer.lifetime, some index⟩
    match initializationState environment state target with
    | .error reason => failed reason
    | .ok status =>
      if mode = .checked ∧ status = .uninitialized then failed .uninitializedGuard
      else match resolveTarget environment state target with
        | .error reason => failed reason
        | .ok (_, _, settings) => match lookupRule settings.cells index with
          | none => failed .unknownRequirement
          | some _ =>
            if status = .uninitialized ∧ environment.uninitializedBehavior = none then failed .unknownUninitializedBehavior
            else
              let result := TypedResourceProtocol.access environment.heap heap request
              let next := { state with heap := some result.1 }
              match result.2 with
              | .error reason => refuse next (some request.pointer.lifetime) (.heap reason)
              | .accessed core => match core.outcome with
                | .undefined => refuse { next with heap := none } (some request.pointer.lifetime) .unexpectedReadResult
                | .value word => match chooseOutcome status environment.uninitializedBehavior word with
                  | .error reason => refuse next (some request.pointer.lifetime) reason
                  | .ok outcome =>
                    let use : Use := ⟨state.current, request, index, core, outcome⟩
                    let knownHeap := if outcome = .undefined then none else next.heap
                    record { next with heap := knownHeap, uses := next.uses ++ [use] }
                      (some request.pointer.lifetime) (.used outcome) (.used use)
              | _ => refuse next (some request.pointer.lifetime) .unexpectedReadResult

abbrev read := readWith .checked
abbrev uncheckedRead := readWith .unchecked

def release (state : State) (pointer : Pointer) : State × Result :=
  match state.heap with
  | none => refuse state (some pointer.lifetime) .unknownHeap
  | some heap =>
    let result := TypedResourceProtocol.release heap pointer
    let next := { state with heap := some result.1 }
    match result.2 with
    | .released => record next (some pointer.lifetime) .released .released
    | .error reason => refuse next (some pointer.lifetime) (.heap reason)
    | _ => refuse next (some pointer.lifetime) .unexpectedReleaseResult

structure Program where
  initialization : Mode
  reading : Mode

abbrev checked : Program := ⟨.checked, .checked⟩
abbrev unchecked : Program := ⟨.unchecked, .unchecked⟩

structure CallerRequest where
  creation : CreateRequest
  assignments : List (Command × Option Int)
  command : Command

/-- The actual returned allocation pointer flows into the initializer and
read. A refusal stops the caller, preserving every earlier store and error. -/
def run (program : Program) (environment : Environment) (state : State) (request : CallerRequest) : State × Result :=
  let created := create environment state request.creation
  match created.2 with
  | .refused _ => created
  | .created pointer =>
    let initialized := initializeWith program.initialization environment created.1 ⟨pointer, request.assignments⟩
    match initialized.2 with
    | .refused _ => initialized
    | .initialized _ => readWith program.reading environment initialized.1 ⟨pointer, request.command⟩
    | _ => refuse initialized.1 (some pointer.lifetime) .unexpectedInitializerResult
  | _ => refuse created.1 none .unexpectedCreationResult

inductive Event where
  | create (request : CreateRequest)
  | store (request : StoreRequest)
  | initializeResource (request : InitializerRequest)
  | read (request : AccessRequest)
  | release (pointer : Pointer)

def Program.dispatch (program : Program) (environment : Environment) (state : State) : Event → State × Result
  | .create request => create environment state request
  | .store request => store environment state request
  | .initializeResource request => initializeWith program.initialization environment state request
  | .read request => readWith program.reading environment state request
  | .release pointer => release state pointer

abbrev Program.step (program : Program) (environment : Environment)
    (state : State) (event : Event) (next : State) : Prop :=
  next = (program.dispatch environment state event).1

end CWE.InitializationProtocol
