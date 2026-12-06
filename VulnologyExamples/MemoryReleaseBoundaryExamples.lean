import Vulnology.CWE.MemoryReleaseExecution
import VulnologyExamples.MemoryReleaseExamples

namespace CWE.MemoryReleaseExamples

open MemoryReleaseProtocol

abbrev errorEnvironment : MemoryReleaseProtocol.Environment :=
  { environment with invalidBehavior := some .returnedError }
abbrev errorInvocation : Invocation := invocation .stack 10 0 none (.returnedError .invalidCall)

def errorContext : CallContext .unchecked errorEnvironment where
  trace := [originEvent .stack]
  before := originState .stack
  reachable := .cons rfl (.nil _)
  request := request 10 0
  execution := errorInvocation
  actual := rfl
  sameRequest := rfl
  original := original .stack
  recorded := List.mem_cons_self
  coreRecorded := List.mem_cons_self
  sameOriginal := rfl
  base := pointer
  offset := 0
  target := rfl
  sameLifetime := rfl
  sameAddress := rfl
  withinBuffer := by decide

theorem returned_error_still_has_actual_invalid_invocation :
    InvalidMemoryRelease errorContext.model 0 errorInvocation := by
  apply known_bad_call_violates_complete_contract errorContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

theorem error_return_is_different_from_guard_refusal :
    (uncheckedRelease errorEnvironment (originState .stack) (request 10 0)).2 = .invoked errorInvocation ∧
    (release errorEnvironment (originState .stack) (request 10 0)).2 = .refused .invalidCall := ⟨rfl, rfl⟩
theorem known_error_preserves_known_actual_heap :
    (uncheckedRelease errorEnvironment (originState .stack) (request 10 0)).1.heapKnown = true ∧
    (uncheckedRelease errorEnvironment (originState .stack) (request 10 0)).1.heap.resources.head?.map TypedResourceProtocol.Resource.live = some true :=
  ⟨rfl, rfl⟩
theorem erroneous_call_records_error_and_preserves_audit_prefix (history : List MemoryReleaseProtocol.Audit) :
    (uncheckedRelease errorEnvironment { originState .stack with audit := history } (request 10 0)).1.audit =
      history ++ [⟨history.length, some 1, .invoked (.returnedError .invalidCall)⟩] := rfl

theorem unknown_pointer_is_not_null_noop :
    (release environment initial ⟨none, 10, none⟩).2 = .refused .unknownPointer := rfl
theorem unknown_original_allocation_is_not_fabricated :
    (uncheckedRelease environment initial (request 10 0)).2 = .refused .unknownOrigin := rfl
theorem unknown_contract_rules_are_not_empty_rules :
    (uncheckedRelease { environment with rules := none } (originState .malloc) (request 10 0)).2 =
      .refused .unknownRules := rfl
theorem unknown_pairings_are_not_a_default_family :
    (uncheckedRelease { environment with pairings := none } (originState .malloc) (request 10 0)).2 =
      .refused .unknownPairings := rfl
theorem unknown_free_family_is_explicit_error :
    (release { environment with freeRoutines := none } (originState .malloc) (request 10 0)).2 =
      .refused .unknownFreeRoutines := rfl
theorem unknown_null_policy_is_not_assumed_noop :
    (release { environment with nullRoutines := none } initial ⟨some .null, 10, none⟩).2 =
      .refused .unknownNullPolicy := rfl
theorem unknown_callee_behavior_is_not_undefined :
    (uncheckedRelease { environment with invalidBehavior := none } (originState .stack) (request 10 0)).2 =
      .refused .unknownInvalidBehavior := rfl
theorem unknown_null_routine_is_not_approved_noop :
    (release environment initial ⟨some .null, 99, none⟩).2 = .refused .invalidCall := rfl
theorem wrong_base_is_not_same_buffer_provenance :
    (uncheckedRelease environment (originState .malloc)
      ⟨some (.reference { pointer with address := 101 } 0), 10, none⟩).2 = .refused .wrongBase := rfl
theorem unrelated_pointer_is_not_an_interior_pointer :
    (uncheckedRelease environment (originState .malloc)
      ⟨some (.reference { pointer with lifetime := 99 } 1), 10, none⟩).2 = .refused .unknownOrigin := rfl
theorem beyond_known_buffer_is_explicit_error :
    (uncheckedRelease environment (originState .malloc) (request 10 99)).2 = .refused .outsideBuffer := rfl

theorem unknown_memory_after_undefined_is_not_a_known_old_heap :
    (release environment
      (uncheckedRelease environment (originState .stack) (request 10 0)).1 (request 10 0)).2 =
      .refused .unknownHeapState := rfl
theorem allocation_cannot_continue_from_unknown_heap :
    (allocate environment
      (uncheckedRelease environment (originState .stack) (request 10 0)).1 1 allocation).2 =
      .refused .unknownHeapState := rfl
theorem initialization_cannot_continue_from_unknown_heap :
    (initializeResource environment
      (uncheckedRelease environment (originState .stack) (request 10 0)).1 .stack 2 allocation).2 =
      .refused .unknownHeapState := rfl

theorem absent_observation_is_not_undefined (history) :
    stackContext.observeOutcome none history = (.error .unknownOutcome, history ++ [.unknownOutcome]) := rfl
theorem known_undefined_observation_is_retained_as_known (history) :
    stackContext.observeOutcome (some .undefined) history = (.ok .undefined, history) := rfl
theorem known_error_observation_is_retained_as_known (history) :
    errorContext.observeOutcome (some (.returnedError .invalidCall)) history =
      (.ok (.returnedError .invalidCall), history) := rfl
theorem false_success_observation_is_retained_error (history) :
    errorContext.observeOutcome (some .freed) history =
      (.error .inconsistentOutcome, history ++ [.inconsistentOutcome]) := rfl

abbrev freedState : MemoryReleaseProtocol.State := (release environment (originState .malloc) (request 10 0)).1
abbrev reusedState : MemoryReleaseProtocol.State := (allocate environment freedState 3 allocation).1
abbrev reusedPointer : TypedResourceProtocol.Pointer := { pointer with lifetime := 2 }
abbrev reusedOriginal : Origin := ⟨2, ⟨2, 2, 100, .structure 7, 1, .allocation⟩, 2, .heap, 3⟩
abbrev reusedRequest : Request := ⟨some (.reference reusedPointer 0), 11, none⟩
abbrev reusedInvocation : Invocation := ⟨3, some reusedOriginal, reusedRequest, .freed⟩

def reusedContext : CallContext .checked environment where
  trace := [originEvent .malloc, .release (request 10 0), .allocate 3 allocation]
  before := reusedState
  reachable := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  request := reusedRequest
  execution := reusedInvocation
  actual := rfl
  sameRequest := rfl
  original := reusedOriginal
  recorded := List.mem_cons_of_mem _ List.mem_cons_self
  coreRecorded := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  sameOriginal := rfl
  base := reusedPointer
  offset := 0
  target := rfl
  sameLifetime := rfl
  sameAddress := rfl
  withinBuffer := by decide

theorem address_reuse_has_new_origin_and_allocator :
    reusedOriginal.original.address = (original .malloc).original.address ∧
    reusedOriginal.original.lifetime ≠ (original .malloc).original.lifetime ∧
    reusedOriginal.allocator ≠ (original .malloc).allocator := ⟨rfl, by decide, by decide⟩
theorem valid_release_after_reuse_has_real_effect :
    (release environment reusedState reusedRequest).2 = .invoked reusedInvocation ∧
    (release environment reusedState reusedRequest).1.heap.resources.head?.map TypedResourceProtocol.Resource.live = some false :=
  ⟨rfl, rfl⟩
theorem correct_new_instance_release_is_not_invalid :
    ¬ InvalidMemoryRelease reusedContext.model 2 reusedInvocation :=
  checked_context_excludes_invalidMemoryRelease reusedContext 2 reusedInvocation
theorem old_origin_does_not_bind_new_instance :
    ¬ reusedContext.model.origin 1 0 1 := by
  rintro ⟨impossible, _⟩
  cases impossible

def staleContext : CallContext .unchecked environment where
  trace := [originEvent .malloc, .release (request 10 0), .allocate 3 allocation]
  before := reusedState
  reachable := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  request := request 10 0
  execution := ⟨3, some (original .malloc), request 10 0, .undefined⟩
  actual := rfl
  sameRequest := rfl
  original := original .malloc
  recorded := List.mem_cons_self
  coreRecorded := List.mem_cons_self
  sameOriginal := rfl
  base := pointer
  offset := 0
  target := rfl
  sameLifetime := rfl
  sameAddress := rfl
  withinBuffer := by decide

theorem stale_reference_is_an_actual_invalid_call :
    InvalidMemoryRelease staleContext.model 0 staleContext.execution := by
  apply known_bad_call_violates_complete_contract staleContext (by decide)
  rintro ⟨prepared, same, valid⟩
  cases same
  cases valid

theorem stale_pointer_cannot_borrow_replacement_allocator :
    ¬ MismatchedMemoryRelease staleContext.model 0 staleContext.execution := by
  rintro ⟨_, allocator, _, _, deallocator, bound, incompatible⟩
  have sameAllocator := bound.2.1.2.2
  have sameRoutine := bound.2.2.2.1.2.2.2.2
  apply incompatible
  refine ⟨[⟨1, 10⟩, ⟨1, 12⟩, ⟨3, 11⟩], rfl, ?_⟩
  rw [sameAllocator, sameRoutine]
  exact List.mem_cons_self

theorem stale_guard_refusal_is_not_actual_release :
    (release environment reusedState (request 10 0)).2 = .refused (.heap .staleLifetime) ∧
    (release environment reusedState (request 10 0)).1.calls = reusedState.calls := ⟨rfl, rfl⟩

end CWE.MemoryReleaseExamples
