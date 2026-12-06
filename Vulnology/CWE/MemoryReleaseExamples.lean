import Vulnology.CWE.MemoryReleaseExecution

namespace CWE.MemoryReleaseExamples

open MemoryReleaseProtocol

abbrev heapEnvironment : TypedResourceProtocol.Environment :=
  ⟨some [⟨1, .structure, 2, 1⟩], some []⟩
abbrev environment : MemoryReleaseProtocol.Environment := ⟨heapEnvironment,
  some [⟨1, 10, .heap, true, false⟩, ⟨1, 12, .heap, true, true⟩, ⟨3, 11, .heap, true, false⟩],
  some [⟨1, 10⟩, ⟨1, 12⟩, ⟨3, 11⟩], some [10], some [10, 11, 12], some .undefined⟩
abbrev allocation : TypedResourceProtocol.OriginRequest := ⟨100, .structure 7, 1, [7, 9]⟩
abbrev pointer : TypedResourceProtocol.Pointer := ⟨100, 1, ⟨.structure 7, some 1⟩, none⟩

inductive Scenario where
  | malloc | newObject | stack | static

def originEvent : Scenario → MemoryReleaseProtocol.Event
  | .malloc => .allocate 1 allocation
  | .newObject => .allocate 3 allocation
  | .stack => .initializeResource .stack 2 allocation
  | .static => .initializeResource .static 4 allocation

def original : Scenario → Origin
  | .malloc => ⟨0, ⟨0, 1, 100, .structure 7, 1, .allocation⟩, 2, .heap, 1⟩
  | .newObject => ⟨0, ⟨0, 1, 100, .structure 7, 1, .allocation⟩, 2, .heap, 3⟩
  | .stack => ⟨0, ⟨0, 1, 100, .structure 7, 1, .initialization⟩, 2, .stack, 2⟩
  | .static => ⟨0, ⟨0, 1, 100, .structure 7, 1, .initialization⟩, 2, .static, 4⟩

abbrev originState (scenario : Scenario) : MemoryReleaseProtocol.State :=
  (dispatch uncheckedRelease environment initial (originEvent scenario)).1
abbrev request (routine offset : Nat) (count : Option Nat := none) : Request :=
  ⟨some (.reference pointer offset), routine, count⟩
abbrev invocation (scenario : Scenario) (routine offset : Nat) (count : Option Nat) (outcome : Outcome) : Invocation :=
  ⟨1, some (original scenario), request routine offset count, outcome⟩

def context (scenario : Scenario) (routine offset : Nat) (count : Option Nat) (outcome : Outcome)
    (within : offset ≤ 2)
    (actual : (uncheckedRelease environment (originState scenario) (request routine offset count)).2 =
      .invoked (invocation scenario routine offset count outcome)) : CallContext .unchecked environment where
  trace := [originEvent scenario]
  before := originState scenario
  reachable := .cons rfl (.nil _)
  request := request routine offset count
  execution := invocation scenario routine offset count outcome
  actual := actual
  sameRequest := rfl
  original := original scenario
  recorded := by cases scenario <;> exact List.mem_cons_self
  coreRecorded := by cases scenario <;> exact List.mem_cons_self
  sameOriginal := rfl
  base := pointer
  offset := offset
  target := rfl
  sameLifetime := by cases scenario <;> rfl
  sameAddress := by cases scenario <;> rfl
  withinBuffer := by cases scenario <;> exact within

abbrev stackContext := context .stack 10 0 none .undefined (by decide) rfl
abbrev staticContext := context .static 10 0 none .undefined (by decide) rfl
abbrev interiorContext := context .malloc 10 1 none .undefined (by decide) rfl
abbrev mismatchContext := context .newObject 10 0 none .undefined (by decide) rfl
abbrev wrongCountContext := context .malloc 12 0 (some 99) .undefined (by decide) rfl

theorem actual_bound {configuration : MemoryReleaseProtocol.Environment}
    (context : CallContext mode configuration)
    (ordered : context.original.occurrence < context.execution.occurrence) :
    context.model.Bound context.original.occurrence context.execution
      context.original.original.lifetime context.original.allocator context.execution.occurrence
      (.reference context.base context.offset) context.request.deallocator :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ordered, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨context.base, context.offset, rfl, context.sameLifetime, context.sameAddress, context.withinBuffer⟩⟩

theorem stack_free_is_nonheap_call : FreeOfNonheapMemory stackContext.model 0 stackContext.execution :=
  ⟨1, 2, 1, .reference pointer 0, 10, actual_bound stackContext (by decide),
    ⟨rfl, by decide⟩, ⟨[10], rfl, List.mem_cons_self⟩⟩
theorem static_free_is_nonheap_call : FreeOfNonheapMemory staticContext.model 0 staticContext.execution :=
  ⟨1, 4, 1, .reference pointer 0, 10, actual_bound staticContext (by decide),
    ⟨rfl, by decide⟩, ⟨[10], rfl, List.mem_cons_self⟩⟩
theorem interior_free_is_same_heap_buffer_nonstart :
    FreeOfNonstartPointer interiorContext.model 0 interiorContext.execution := by
  refine ⟨1, 1, 1, .reference pointer 1, 10, actual_bound interiorContext (by decide),
    ⟨rfl, rfl⟩, ⟨[10], rfl, List.mem_cons_self⟩, ?_⟩
  rintro ⟨base, impossible, _⟩
  cases impossible

theorem new_free_is_actual_allocator_mismatch :
    MismatchedMemoryRelease mismatchContext.model 0 mismatchContext.execution := by
  refine ⟨1, 3, 1, .reference pointer 0, 10, actual_bound mismatchContext (by decide), ?_⟩
  rintro ⟨pairings, same, member⟩
  cases same
  exact (by decide : ¬ Pairing.mk 3 10 ∈ [⟨1, 10⟩, ⟨1, 12⟩, ⟨3, 11⟩]) member

theorem known_bad_call_violates_complete_contract
    {configuration : MemoryReleaseProtocol.Environment}
    (context : CallContext mode configuration)
    (ordered : context.original.occurrence < context.execution.occurrence)
    (wrong : ¬ CallApproved configuration context.before context.request) :
    InvalidMemoryRelease context.model context.original.occurrence context.execution :=
  ⟨context.original.original.lifetime, context.original.allocator, context.execution.occurrence,
    .reference context.base context.offset, context.request.deallocator, actual_bound context ordered, wrong⟩

theorem stack_call_is_invalid_release : InvalidMemoryRelease stackContext.model 0 stackContext.execution := by
  apply known_bad_call_violates_complete_contract stackContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

theorem interior_call_is_invalid_release : InvalidMemoryRelease interiorContext.model 0 interiorContext.execution := by
  apply known_bad_call_violates_complete_contract interiorContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

theorem mismatched_call_is_invalid_release : InvalidMemoryRelease mismatchContext.model 0 mismatchContext.execution := by
  apply known_bad_call_violates_complete_contract mismatchContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

/-- Correct allocator/deallocator and base pointer still leave a complete
sized-release contract obligation; this is independent of the leaf predicates. -/
theorem wrong_count_is_independent_invalid_release :
    InvalidMemoryRelease wrongCountContext.model 0 wrongCountContext.execution := by
  apply known_bad_call_violates_complete_contract wrongCountContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

theorem wrong_count_is_not_nonheap : ¬ FreeOfNonheapMemory wrongCountContext.model 0 wrongCountContext.execution := by
  rintro ⟨_, _, _, _, _, _, ⟨_, impossible⟩, _⟩
  exact impossible rfl

theorem wrong_count_is_not_nonstart : ¬ FreeOfNonstartPointer wrongCountContext.model 0 wrongCountContext.execution := by
  rintro ⟨resource, _, _, target, _, bound, _, _, wrong⟩
  rcases bound.2.2.2.1 with ⟨_, sameResource, _, sameTarget, _⟩
  exact wrong ⟨pointer, sameTarget, sameResource.symm⟩

theorem wrong_count_is_not_allocator_mismatch :
    ¬ MismatchedMemoryRelease wrongCountContext.model 0 wrongCountContext.execution := by
  rintro ⟨_, allocator, _, _, deallocator, bound, wrong⟩
  have sameAllocator := bound.2.1.2.2
  have sameRoutine := bound.2.2.2.1.2.2.2.2
  apply wrong
  refine ⟨[⟨1, 10⟩, ⟨1, 12⟩, ⟨3, 11⟩], rfl, ?_⟩
  rw [sameAllocator, sameRoutine]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem guard_rejects_without_invoking_deallocator :
    (release environment (originState .stack) (request 10 0)).2 = .refused .invalidCall ∧
    (release environment (originState .stack) (request 10 0)).1.calls = [] := ⟨rfl, rfl⟩

theorem undefined_call_does_not_invent_a_known_post_heap :
    (uncheckedRelease environment (originState .stack) (request 10 0)).2 = .invoked stackContext.execution ∧
    (uncheckedRelease environment (originState .stack) (request 10 0)).1.heapKnown = false := ⟨rfl, rfl⟩

theorem valid_free_changes_actual_heap_liveness :
    (release environment (originState .malloc) (request 10 0)).2 =
      .invoked (invocation .malloc 10 0 none .freed) ∧
    (release environment (originState .malloc) (request 10 0)).1.heap.resources.head?.map TypedResourceProtocol.Resource.live =
      some false := ⟨rfl, rfl⟩

theorem correct_new_delete_is_available :
    (release environment (originState .newObject) (request 11 0)).2 =
      .invoked (invocation .newObject 11 0 none .freed) := rfl

theorem correct_sized_release_is_available :
    (release environment (originState .malloc) (request 12 0 (some 2))).2 =
      .invoked (invocation .malloc 12 0 (some 2) .freed) := rfl

theorem null_free_is_an_actual_approved_noop :
    (release environment initial ⟨some .null, 10, none⟩).2 =
      .invoked ⟨0, none, ⟨some .null, 10, none⟩, .noOp⟩ ∧
    (release environment initial ⟨some .null, 10, none⟩).1.heap.resources = [] := ⟨rfl, rfl⟩

end CWE.MemoryReleaseExamples
