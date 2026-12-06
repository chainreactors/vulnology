import Vulnology.CWE.NullPointerModel
import Vulnology.Mod.TypedResourceProtocol

/-! Explicit nullable values and actual producer/check/read operations. Real
nonnull reads reuse the existing typed heap. Missing observations, a completed
NULL return, no returned value, runtime faults and undefined are distinct. -/
namespace CWE.NullPointerProtocol

open TypedResourceProtocol

inductive Nullable where
  | null
  | pointer (value : Pointer)
  deriving DecidableEq

inductive NullBehavior where
  | fault | undefined

structure Binding where
  key : Nat
  pointer : Pointer

structure Environment where
  heap : TypedResourceProtocol.Environment
  resolver : Option (List Binding)
  nullBehavior : Option NullBehavior

inductive Function where
  | lookup (key : Nat)
  | constantNull | noReturn
  deriving DecidableEq

inductive CallStatus where
  | success | failure | thrown
  deriving DecidableEq

structure Call where
  occurrence : Nat
  function : Function
  value : Option Nullable
  status : CallStatus

inductive CheckMode where
  | correct | wrongFalse
  deriving DecidableEq

structure Check where
  occurrence : Nat
  call : Nat
  value : Nullable
  exceptional : Bool

inductive Operand where
  | returned (call : Nat)
  | literal (observed : Option Nullable)
  deriving DecidableEq

structure Request where
  operand : Operand
  command : Command

inductive Failure where
  | unknownHeap | unknownResolver | unknownNullBehavior | unknownPointer
  | unknownCall | noReturnedValue | duplicateCheck | checkNotConfigured
  | nullGuard | exceptionalReturn | producerException | unknownOutcome | inconsistentOutcome
  | unexpectedAllocationResult | unexpectedReadResult | unexpectedProducerResult | unexpectedCheckResult | unexpectedReleaseResult
  | heap (reason : TypedResourceProtocol.Failure)
  deriving DecidableEq

inductive ReadOutcome where
  | value (word : Int)
  | nullFault | undefined
  deriving DecidableEq

structure Read where
  occurrence : Nat
  request : Request
  pointer : Nullable
  source : Option Nat
  outcome : ReadOutcome
  core : Option AccessExecution

inductive AuditOutcome where
  | allocated | released | called (status : CallStatus) | checked (exceptional : Bool)
  | inspected | read (outcome : ReadOutcome) | refused (reason : Failure) | stopped (reason : Failure)

structure Audit where
  occurrence : Nat
  source : Option Nat
  outcome : AuditOutcome

structure State where
  heap : Option TypedResourceProtocol.State
  calls : List Call
  checks : List Check
  reads : List Read
  audit : List Audit

inductive Result where
  | allocated (pointer : Pointer)
  | released
  | called (call : Call)
  | checked (check : Check)
  | inspected (pointer : Nullable)
  | read (execution : Read)
  | refused (reason : Failure)
  | stopped (reason : Failure)

abbrev initial : State := ⟨some TypedResourceProtocol.initial, [], [], [], []⟩
abbrev State.current (state : State) : Nat := state.audit.length

def record (state : State) (source : Option Nat) (outcome : AuditOutcome) (result : Result) : State × Result :=
  ({ state with audit := state.audit ++ [⟨state.current, source, outcome⟩] }, result)

def refuse (state : State) (source : Option Nat) (reason : Failure) : State × Result :=
  record state source (.refused reason) (.refused reason)

def allocate (environment : Environment) (state : State) (request : OriginRequest) : State × Result :=
  match state.heap with
  | none => refuse state none .unknownHeap
  | some heap =>
    let result := TypedResourceProtocol.allocate environment.heap heap request
    let next := { state with heap := some result.1 }
    match result.2 with
    | .originated pointer => record next none .allocated (.allocated pointer)
    | .error reason => refuse next none (.heap reason)
    | _ => refuse next none .unexpectedAllocationResult

/-- Lifetime changes reuse the core operation; a failed release remains an
explicit error, never a fabricated NULL pointer or a successful release. -/
def release (state : State) (pointer : Pointer) : State × Result :=
  match state.heap with
  | none => refuse state none .unknownHeap
  | some heap =>
    let result := TypedResourceProtocol.release heap pointer
    let next := { state with heap := some result.1 }
    match result.2 with
    | .released => record next none .released .released
    | .error reason => refuse next none (.heap reason)
    | _ => refuse next none .unexpectedReleaseResult

def lookupBinding : List Binding → Nat → Option Pointer
  | [], _ => none
  | binding :: rest, key => if binding.key = key then some binding.pointer else lookupBinding rest key

def lookupCall : List Call → Nat → Option Call
  | [], _ => none
  | call :: rest, occurrence => if call.occurrence = occurrence then some call else lookupCall rest occurrence

def lookupCheck : List Check → Nat → Option Check
  | [], _ => none
  | check :: rest, call => if check.call = call then some check else lookupCheck rest call

/-- A real lookup failure returns known NULL. A pure NULL value is legitimate
success; a thrown invocation has no completed returned value. Unknown resolver
metadata supplies neither a known failure nor a fictional NULL return. -/
def produce (environment : Environment) (state : State) (function : Function) : State × Result :=
  let completed := fun value status =>
    let call : Call := ⟨state.current, function, value, status⟩
    record { state with calls := state.calls ++ [call] } (some call.occurrence) (.called status) (.called call)
  match function with
  | .constantNull => completed (some .null) .success
  | .noReturn => completed none .thrown
  | .lookup key => match environment.resolver with
    | none => refuse state none .unknownResolver
    | some bindings => match lookupBinding bindings key with
      | none => completed (some .null) .failure
      | some pointer => completed (some (.pointer pointer)) .success

def isNull : Nullable → Bool
  | .null => true
  | .pointer _ => false

/-- Checks use the actual returned value of the selected invocation. The
original call record is immutable. A duplicate check is explicit, rather than
silently overwriting a previously recorded decision. -/
def check (mode : CheckMode) (state : State) (occurrence : Nat) : State × Result :=
  match lookupCall state.calls occurrence with
  | none => refuse state (some occurrence) .unknownCall
  | some call => match call.value with
    | none => refuse state (some occurrence) .noReturnedValue
    | some value =>
      if (lookupCheck state.checks occurrence).isSome then refuse state (some occurrence) .duplicateCheck
      else
        let exceptional := match mode with | .correct => isNull value | .wrongFalse => false
        let checked : Check := ⟨state.current, occurrence, value, exceptional⟩
        record { state with checks := state.checks ++ [checked] } (some occurrence)
          (.checked exceptional) (.checked checked)

def resolveOperand (state : State) : Operand → Except Failure (Nullable × Option Nat)
  | .literal none => .error .unknownPointer
  | .literal (some pointer) => .ok (pointer, none)
  | .returned occurrence => match lookupCall state.calls occurrence with
    | none => .error .unknownCall
    | some call => match call.value with
      | none => .error .noReturnedValue
      | some value => .ok (value, some call.occurrence)

def inspect (state : State) (operand : Operand) : State × Result :=
  match resolveOperand state operand with
  | .error reason => refuse state none reason
  | .ok (pointer, source) => record state source .inspected (.inspected pointer)

/-- The caller's NULL guard is outside the actual read primitive. A primitive
NULL fault remains an actual dereference; a pre-read refusal is not one.
Known undefined invalidates the current heap instead of inventing a value or
reusing the pre-read snapshot as a known post-state. -/
def readWith (mode : Mode) (environment : Environment) (state : State) (request : Request) : State × Result :=
  match state.heap with
  | none => refuse state none .unknownHeap
  | some heap => match resolveOperand state request.operand with
    | .error reason => refuse state none reason
    | .ok (pointer, source) =>
      let completed := fun nextHeap outcome core =>
        let execution : Read := ⟨state.current, request, pointer, source, outcome, core⟩
        record { state with heap := nextHeap, reads := state.reads ++ [execution] } source
          (.read outcome) (.read execution)
      match pointer with
      | .null =>
        if mode = .checked then refuse state source .nullGuard
        else match environment.nullBehavior with
          | none => refuse state source .unknownNullBehavior
          | some .fault => completed (some heap) .nullFault none
          | some .undefined => completed none .undefined none
      | .pointer value =>
        let result := TypedResourceProtocol.access environment.heap heap ⟨value, request.command⟩
        match result.2 with
        | .accessed actual => match actual.outcome with
          | .value word => completed (some result.1) (.value word) (some actual)
          | .undefined => completed none .undefined (some actual)
        | .error reason => refuse { state with heap := some result.1 } source (.heap reason)
        | _ => refuse { state with heap := some result.1 } source .unexpectedReadResult

abbrev read := readWith .checked
abbrev uncheckedRead := readWith .unchecked

structure Program where
  checkMode : Option CheckMode
  readMode : Mode

abbrev checked : Program := ⟨some .correct, .checked⟩
abbrev unchecked : Program := ⟨none, .unchecked⟩
abbrev wrongCheck : Program := ⟨some .wrongFalse, .unchecked⟩
abbrev ignoreCorrectCheck : Program := ⟨some .correct, .unchecked⟩

def Program.check (program : Program) (state : State) (call : Nat) : State × Result :=
  match program.checkMode with
  | none => refuse state (some call) .checkNotConfigured
  | some mode => CWE.NullPointerProtocol.check mode state call

/-- A complete caller operation performs real producer/check/read operations.
Its check mode is not evidence that a check occurred; the resulting immutable
check ledger is the evidence. -/
def run (program : Program) (environment : Environment) (state : State)
    (function : Function) (command : Command) : State × Result :=
  let produced := produce environment state function
  match produced.2 with
  | .called call =>
    match call.value with
    | none => record produced.1 (some call.occurrence) (.stopped .producerException) (.stopped .producerException)
    | some _ => match program.checkMode with
      | none => readWith program.readMode environment produced.1 ⟨.returned call.occurrence, command⟩
      | some _ =>
        let inspected := program.check produced.1 call.occurrence
        match inspected.2 with
        | .checked observed =>
          if observed.exceptional = true ∧ program.readMode = .checked then
            record inspected.1 (some call.occurrence) (.stopped .exceptionalReturn) (.stopped .exceptionalReturn)
          else readWith program.readMode environment inspected.1 ⟨.returned call.occurrence, command⟩
        | .refused _ => inspected
        | _ => refuse inspected.1 (some call.occurrence) .unexpectedCheckResult
  | .refused _ => produced
  | _ => refuse produced.1 none .unexpectedProducerResult

inductive Event where
  | allocate (request : OriginRequest)
  | produce (function : Function)
  | release (pointer : Pointer)
  | check (call : Nat)
  | inspect (operand : Operand)
  | read (request : Request)

abbrev ProduceOperation := Environment → State → Function → State × Result
abbrev ReadOperation := Environment → State → Request → State × Result

def Program.dispatch (program : Program) (environment : Environment) (state : State) : Event → State × Result
  | .allocate request => allocate environment state request
  | .produce function => produce environment state function
  | .release pointer => release state pointer
  | .check call => program.check state call
  | .inspect operand => inspect state operand
  | .read request => readWith program.readMode environment state request

abbrev Program.step (program : Program) (environment : Environment)
    (state : State) (event : Event) (next : State) : Prop :=
  next = (program.dispatch environment state event).1

end CWE.NullPointerProtocol
