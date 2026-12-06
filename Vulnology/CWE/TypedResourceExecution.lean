import Vulnology.CWE.TypedResourceModel
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.TypedResourceProtocol

/-! Execution-indexed adapters. A context contains a real closed Step/Runs
history, its actual primitive result and the independently matched original
allocation/initialization record. A caller cannot manufacture a type-confusion
witness by supplying an access label, an address or an asserted generation. -/
namespace CWE.TypedResourceProtocol

structure Program where
  castMode : Mode
  accessMode : Mode

abbrev checked : Program := ⟨.checked, .checked⟩
abbrev unchecked : Program := ⟨.unchecked, .unchecked⟩

abbrev Program.step (program : Program) (environment : Environment) :=
  Step (castWith program.castMode) (accessWith program.accessMode) environment

/-- Proofs bind all immutable origin metadata, while identity remains the
opaque lifetime id. An arbitrary state/report with matching type labels does
not establish this execution context. -/
structure OriginExecution (program : Program) (environment : Environment) where
  trace : List Event
  before : State
  reachable : TransitionSystem.Runs (program.step environment) initial trace before
  original : OriginRecord
  recorded : EventRecord.origin original ∈ before.events

structure AccessContext (program : Program) (environment : Environment)
    extends OriginExecution program environment where
  request : AccessRequest
  execution : AccessExecution
  actual : (accessWith program.accessMode environment before request).2 = .accessed execution
  sameLifetime : original.lifetime = execution.resource.lifetime
  sameOccurrence : original.occurrence = execution.resource.origin
  sameAddress : original.address = execution.resource.address
  sameType : original.type = execution.resource.type
  sameLayout : original.layout = execution.resource.layout
  sameKind : original.kind = execution.resource.originKind

structure CastContext (program : Program) (environment : Environment)
    extends OriginExecution program environment where
  request : CastRequest
  execution : CastExecution
  actual : (castWith program.castMode environment before request).2 = .casted execution
  sameLifetime : original.lifetime = execution.resource.lifetime
  sameOccurrence : original.occurrence = execution.resource.origin
  sameAddress : original.address = execution.resource.address
  sameType : original.type = execution.resource.type
  sameLayout : original.layout = execution.resource.layout
  sameKind : original.kind = execution.resource.originKind

abbrev releasedAt (state : State) (resource moment : Nat) : Prop :=
  EventRecord.release moment resource ∈ state.events

/-- Moments are actual machine-generated occurrence ids, not wall-clock or
arbitrary client log positions. The order is the closed dispatch invocation
chain. Only the context's real access supplies `operates`/`accesses`. -/
abbrev AccessContext.model (context : AccessContext program environment) :
    TypedResource Nat Nat TypeTag AccessExecution where
  history := {
    before := Nat.lt
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans
    inScope := fun resource _ => resource = context.original.lifetime
    acquired := fun resource moment => ∃ original,
      EventRecord.origin original ∈ context.before.events ∧ original.lifetime = resource ∧ original.occurrence = moment
    lifetimeEnded := releasedAt context.before
    released := releasedAt context.before
    expired := fun _ _ => False
    revoked := fun _ _ => False
    operates := fun resource moment =>
      (resource = context.execution.resource.lifetime ∧ moment = context.execution.occurrence) ∨
      releasedAt context.before resource moment ∨ ∃ access,
        EventRecord.access access ∈ context.before.events ∧ access.resource.lifetime = resource ∧ access.occurrence = moment }
  origin := fun resource moment kind type =>
    resource = context.original.lifetime ∧ moment = context.original.occurrence ∧
    kind = context.original.kind ∧ type = context.original.type
  accesses := fun access resource moment type => access = context.execution ∧
    resource = context.execution.resource.lifetime ∧ moment = context.execution.occurrence ∧
    type = context.execution.request.pointer.view.type
  compatible := fun _ _ originalType access accessedType =>
    originalType = access.resource.type ∧ accessedType = access.request.pointer.view.type ∧
    compatibility environment access.resource access.request.pointer.view access.request.command = .ok true

/-- 588 uses the actual cast result, not merely equal pointer addresses. The
cast is found in the access's already executed event history; source and target
metadata come from that actual cast execution. -/
abbrev AccessContext.pointerModel (context : AccessContext program environment) :
    StructurePointerAccess Nat Nat TypeTag AccessExecution CastExecution Pointer Nat where
  resource := context.model
  casts := fun cast resource moment pointer sourceType targetType =>
    EventRecord.cast cast ∈ context.before.events ∧ resource = cast.resource.lifetime ∧
    moment = cast.occurrence ∧ pointer = cast.pointer ∧ sourceType = cast.resource.type ∧
    targetType = cast.pointer.view.type
  accessPointer := fun access pointer => access.request.pointer = pointer
  field := fun access field => access.request.command = .field field
  structureType := fun type => ∃ name, type = .structure name
  nonstructureType := fun type => type = .scalar

theorem checked_access_context_excludes_typeConfusion (context : AccessContext program environment)
    (checks : program.accessMode = .checked)
    (original : Nat) (access : AccessExecution) :
    ¬ IncompatibleTypedResourceAccess context.model original access := by
  apply compatibleActualResourceAccesses_exclude_typeConfusion
  intro resource kind originalType accessedType current origin actual
  rcases origin with ⟨_, _, _, sameType⟩
  rcases actual with ⟨rfl, _, _, sameAccessed⟩
  have actual : (access environment context.before context.request).2 = .accessed context.execution := by
    simpa only [checks] using context.actual
  exact ⟨sameType.trans context.sameType, sameAccessed, checked_access_compatible actual⟩

theorem checked_context_excludes_typeConfusion (context : AccessContext checked environment)
    (original : Nat) (access : AccessExecution) :
    ¬ IncompatibleTypedResourceAccess context.model original access :=
  checked_access_context_excludes_typeConfusion context rfl original access

/-- A known undefined primitive outcome is not an absent external observation.
The expected value comes from a proved actual execution, never a caller label. -/
def AccessContext.observeOutcome (context : AccessContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  let result := match observed with
    | none => .error .unknownOutcome
    | some outcome => if outcome = context.execution.outcome then .ok outcome else .error .inconsistentOutcome
  retainObservation result history

end CWE.TypedResourceProtocol
