import Vulnology.CWE.MemoryReleaseProtocol

/-! Execution adapters require real closed histories and actual invocations.
Neither an audit verdict nor an attempted pre-call guard supplies a witness. -/
namespace CWE.MemoryReleaseProtocol

open TypedResourceProtocol

structure CallContext (mode : Mode) (environment : Environment) where
  trace : List Event
  before : State
  reachable : TransitionSystem.Runs (Step (handle mode) environment) initial trace before
  request : Request
  execution : Invocation
  actual : (handle mode environment before request).2 = .invoked execution
  sameRequest : execution.request = request
  original : Origin
  recorded : original ∈ before.origins
  coreRecorded : TypedResourceProtocol.EventRecord.origin original.original ∈ before.heap.events
  sameOriginal : execution.origin = some original
  base : Pointer
  offset : Nat
  target : request.pointer = some (.reference base offset)
  sameLifetime : base.lifetime = original.original.lifetime
  sameAddress : base.address = original.original.address
  withinBuffer : offset ≤ original.extent

abbrev CallContext.model (context : CallContext mode environment) :
    MemoryRelease Nat Nat Target Nat Nat Invocation where
  history := {
    before := Nat.lt
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans
    inScope := fun resource _ => resource = context.original.original.lifetime
    acquired := fun resource moment => ∃ original,
      original ∈ context.before.origins ∧ original.original.lifetime = resource ∧ original.occurrence = moment
    lifetimeEnded := fun resource moment => ∃ call,
      call ∈ context.before.calls ∧ call.occurrence = moment ∧ call.outcome = .freed ∧
      ∃ original, call.origin = some original ∧ original.original.lifetime = resource
    released := fun resource moment => ∃ call,
      call ∈ context.before.calls ∧ call.occurrence = moment ∧ call.outcome = .freed ∧
      ∃ original, call.origin = some original ∧ original.original.lifetime = resource
    expired := fun _ _ => False
    revoked := fun _ _ => False
    operates := fun resource moment =>
      resource = context.original.original.lifetime ∧ moment = context.execution.occurrence }
  origin := fun resource moment allocator =>
    resource = context.original.original.lifetime ∧ moment = context.original.occurrence ∧
    allocator = context.original.allocator
  invokes := fun attempt resource moment pointer deallocator =>
    attempt = context.execution ∧ resource = context.original.original.lifetime ∧
    moment = context.execution.occurrence ∧ pointer = .reference context.base context.offset ∧
    deallocator = context.request.deallocator
  references := fun pointer resource => ∃ base offset,
    pointer = .reference base offset ∧ base.lifetime = resource ∧
    base.address = context.original.original.address ∧ offset ≤ context.original.extent
  heap := fun resource => resource = context.original.original.lifetime ∧ context.original.storage = .heap
  nonHeap := fun resource => resource = context.original.original.lifetime ∧ context.original.storage ≠ .heap
  bufferStart := fun resource pointer => ∃ base,
    pointer = .reference base 0 ∧ base.lifetime = resource
  freeRoutine := fun routine => ∃ routines,
    environment.freeRoutines = some routines ∧ routine ∈ routines
  paired := fun allocator deallocator => ∃ pairings,
    environment.pairings = some pairings ∧ Pairing.mk allocator deallocator ∈ pairings
  contract := fun _ _ _ _ _ _ => CallApproved environment context.before context.request

theorem checked_context_excludes_invalidMemoryRelease
    (context : CallContext .checked environment) (original : Nat) (attempt : Invocation) :
    ¬ InvalidMemoryRelease context.model original attempt := by
  apply approvedActualMemoryReleases_exclude_invalidMemoryRelease
  intro resource allocator current pointer deallocator _
  exact checked_actual_call_is_approved context.actual

/-- Expected outcomes come only from proved actual calls. Error and undefined
are both known outcomes; absent or inconsistent observations remain errors. -/
def CallContext.observeOutcome (context : CallContext mode environment)
    (observed : Option Outcome) (history : List Failure) : Except Failure Outcome × List Failure :=
  let result := match observed with
    | none => .error .unknownOutcome
    | some outcome => if outcome = context.execution.outcome then .ok outcome else .error .inconsistentOutcome
  (result, match result with | .ok _ => history | .error reason => history ++ [reason])

end CWE.MemoryReleaseProtocol
