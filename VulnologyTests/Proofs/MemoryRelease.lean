import Vulnology.Mod.MemoryRelease

namespace VulnologyTests.Proofs.MemoryRelease

theorem memory_release_actual_bound : (
∀ {mode : CWE.TypedResourceProtocol.Mode}
  {configuration : CWE.MemoryReleaseProtocol.Environment}
  (context : CWE.MemoryReleaseProtocol.CallContext mode configuration),
  context.original.occurrence < context.execution.occurrence →
    context.model.Bound context.original.occurrence context.execution context.original.original.lifetime
      context.original.allocator context.execution.occurrence
      (CWE.MemoryReleaseProtocol.Target.reference context.base context.offset) context.request.deallocator
) :=
CWE.MemoryReleaseExamples.actual_bound

theorem memory_release_stack_free_is_nonheap_call : (
CWE.FreeOfNonheapMemory
  CWE.MemoryReleaseExamples.stackContext.model 0 CWE.MemoryReleaseExamples.stackContext.execution
) :=
CWE.MemoryReleaseExamples.stack_free_is_nonheap_call

theorem memory_release_static_free_is_nonheap_call : (
CWE.FreeOfNonheapMemory
  CWE.MemoryReleaseExamples.staticContext.model 0 CWE.MemoryReleaseExamples.staticContext.execution
) :=
CWE.MemoryReleaseExamples.static_free_is_nonheap_call

theorem memory_release_interior_free_is_same_heap_buffer_nonstart : (
CWE.FreeOfNonstartPointer
  CWE.MemoryReleaseExamples.interiorContext.model 0 CWE.MemoryReleaseExamples.interiorContext.execution
) :=
CWE.MemoryReleaseExamples.interior_free_is_same_heap_buffer_nonstart

theorem memory_release_new_free_is_actual_allocator_mismatch : (
CWE.MismatchedMemoryRelease
  CWE.MemoryReleaseExamples.mismatchContext.model 0 CWE.MemoryReleaseExamples.mismatchContext.execution
) :=
CWE.MemoryReleaseExamples.new_free_is_actual_allocator_mismatch

theorem memory_release_known_bad_call_violates_complete_contract : (
∀ {mode : CWE.TypedResourceProtocol.Mode}
  {configuration : CWE.MemoryReleaseProtocol.Environment}
  (context : CWE.MemoryReleaseProtocol.CallContext mode configuration),
  context.original.occurrence < context.execution.occurrence →
    ¬CWE.MemoryReleaseProtocol.CallApproved configuration context.before context.request →
      CWE.InvalidMemoryRelease context.model context.original.occurrence context.execution
) :=
CWE.MemoryReleaseExamples.known_bad_call_violates_complete_contract

theorem memory_release_stack_call_is_invalid_release : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.stackContext.model 0 CWE.MemoryReleaseExamples.stackContext.execution
) :=
CWE.MemoryReleaseExamples.stack_call_is_invalid_release

theorem memory_release_interior_call_is_invalid_release : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.interiorContext.model 0 CWE.MemoryReleaseExamples.interiorContext.execution
) :=
CWE.MemoryReleaseExamples.interior_call_is_invalid_release

theorem memory_release_mismatched_call_is_invalid_release : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.mismatchContext.model 0 CWE.MemoryReleaseExamples.mismatchContext.execution
) :=
CWE.MemoryReleaseExamples.mismatched_call_is_invalid_release

theorem memory_release_wrong_count_is_independent_invalid_release : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.wrongCountContext.model 0 CWE.MemoryReleaseExamples.wrongCountContext.execution
) :=
CWE.MemoryReleaseExamples.wrong_count_is_independent_invalid_release

theorem memory_release_wrong_count_is_not_nonheap : (
¬CWE.FreeOfNonheapMemory
    CWE.MemoryReleaseExamples.wrongCountContext.model 0 CWE.MemoryReleaseExamples.wrongCountContext.execution
) :=
CWE.MemoryReleaseExamples.wrong_count_is_not_nonheap

theorem memory_release_wrong_count_is_not_nonstart : (
¬CWE.FreeOfNonstartPointer
    CWE.MemoryReleaseExamples.wrongCountContext.model 0 CWE.MemoryReleaseExamples.wrongCountContext.execution
) :=
CWE.MemoryReleaseExamples.wrong_count_is_not_nonstart

theorem memory_release_wrong_count_is_not_allocator_mismatch : (
¬CWE.MismatchedMemoryRelease
    CWE.MemoryReleaseExamples.wrongCountContext.model 0 CWE.MemoryReleaseExamples.wrongCountContext.execution
) :=
CWE.MemoryReleaseExamples.wrong_count_is_not_allocator_mismatch

theorem memory_release_guard_rejects_without_invoking_deallocator : (
(CWE.MemoryReleaseProtocol.release
        CWE.MemoryReleaseExamples.environment
        (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.invalidCall ∧
  (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst.calls =
    []
) :=
CWE.MemoryReleaseExamples.guard_rejects_without_invoking_deallocator

theorem memory_release_undefined_call_does_not_invent_a_known_post_heap : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
        CWE.MemoryReleaseExamples.environment
        (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.invoked CWE.MemoryReleaseExamples.stackContext.execution ∧
  (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.environment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst.heapKnown =
    Bool.false
) :=
CWE.MemoryReleaseExamples.undefined_call_does_not_invent_a_known_post_heap

theorem memory_release_valid_free_changes_actual_heap_liveness : (
(CWE.MemoryReleaseProtocol.release
        CWE.MemoryReleaseExamples.environment
        (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.invoked
      (CWE.MemoryReleaseExamples.invocation CWE.MemoryReleaseExamples.Scenario.malloc 10 0 Option.none
        CWE.MemoryReleaseProtocol.Outcome.freed) ∧
  Option.map CWE.TypedResourceProtocol.Resource.live
      (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment
                (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
                (CWE.MemoryReleaseExamples.request 10 0)).fst.heap.resources.head? =
    Option.some Bool.false
) :=
CWE.MemoryReleaseExamples.valid_free_changes_actual_heap_liveness

theorem memory_release_correct_new_delete_is_available : (
(CWE.MemoryReleaseProtocol.release
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.newObject)
      (CWE.MemoryReleaseExamples.request 11 0)).snd =
  CWE.MemoryReleaseProtocol.Result.invoked
    (CWE.MemoryReleaseExamples.invocation CWE.MemoryReleaseExamples.Scenario.newObject 11 0 Option.none
      CWE.MemoryReleaseProtocol.Outcome.freed)
) :=
CWE.MemoryReleaseExamples.correct_new_delete_is_available

theorem memory_release_correct_sized_release_is_available : (
(CWE.MemoryReleaseProtocol.release
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      (CWE.MemoryReleaseExamples.request 12 0 (Option.some 2))).snd =
  CWE.MemoryReleaseProtocol.Result.invoked
    (CWE.MemoryReleaseExamples.invocation CWE.MemoryReleaseExamples.Scenario.malloc 12 0 (Option.some 2)
      CWE.MemoryReleaseProtocol.Outcome.freed)
) :=
CWE.MemoryReleaseExamples.correct_sized_release_is_available

theorem memory_release_null_free_is_an_actual_approved_noop : (
(CWE.MemoryReleaseProtocol.release
        CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial
        { pointer := Option.some CWE.MemoryReleaseProtocol.Target.null, deallocator := 10, count := Option.none }).snd =
    CWE.MemoryReleaseProtocol.Result.invoked
      { occurrence := 0, origin := Option.none,
        request :=
          { pointer := Option.some CWE.MemoryReleaseProtocol.Target.null, deallocator := 10, count := Option.none },
        outcome := CWE.MemoryReleaseProtocol.Outcome.noOp } ∧
  (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial
            { pointer := Option.some CWE.MemoryReleaseProtocol.Target.null, deallocator := 10,
              count := Option.none }).fst.heap.resources =
    []
) :=
CWE.MemoryReleaseExamples.null_free_is_an_actual_approved_noop

theorem memory_release_returned_error_still_has_actual_invalid_invocation : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.errorContext.model 0 CWE.MemoryReleaseExamples.errorInvocation
) :=
CWE.MemoryReleaseExamples.returned_error_still_has_actual_invalid_invocation

theorem memory_release_error_return_is_different_from_guard_refusal : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
        CWE.MemoryReleaseExamples.errorEnvironment
        (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.invoked CWE.MemoryReleaseExamples.errorInvocation ∧
  (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.errorEnvironment
        (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.invalidCall
) :=
CWE.MemoryReleaseExamples.error_return_is_different_from_guard_refusal

theorem memory_release_known_error_preserves_known_actual_heap : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
          CWE.MemoryReleaseExamples.errorEnvironment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst.heapKnown =
    Bool.true ∧
  Option.map CWE.TypedResourceProtocol.Resource.live
      (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.errorEnvironment
                (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
                (CWE.MemoryReleaseExamples.request 10 0)).fst.heap.resources.head? =
    Option.some Bool.true
) :=
CWE.MemoryReleaseExamples.known_error_preserves_known_actual_heap

theorem memory_release_erroneous_call_records_error_and_preserves_audit_prefix : (
∀
  (history : List CWE.MemoryReleaseProtocol.Audit),
  (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.errorEnvironment
          (let __src := CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack;
          { heap := __src.heap, heapKnown := __src.heapKnown, origins := __src.origins, calls := __src.calls,
            audit := history })
          (CWE.MemoryReleaseExamples.request 10 0)).fst.audit =
    history ++
      [{ occurrence := history.length, lifetime := Option.some 1,
          outcome :=
            CWE.MemoryReleaseProtocol.AuditOutcome.invoked
              (CWE.MemoryReleaseProtocol.Outcome.returnedError CWE.MemoryReleaseProtocol.Failure.invalidCall) }]
) :=
CWE.MemoryReleaseExamples.erroneous_call_records_error_and_preserves_audit_prefix

theorem memory_release_unknown_pointer_is_not_null_noop : (
(CWE.MemoryReleaseProtocol.release
      CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial
      { pointer := Option.none, deallocator := 10, count := Option.none }).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownPointer
) :=
CWE.MemoryReleaseExamples.unknown_pointer_is_not_null_noop

theorem memory_release_unknown_original_allocation_is_not_fabricated : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownOrigin
) :=
CWE.MemoryReleaseExamples.unknown_original_allocation_is_not_fabricated

theorem memory_release_unknown_contract_rules_are_not_empty_rules : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      (let __src := CWE.MemoryReleaseExamples.environment;
      { heap := __src.heap, rules := Option.none, pairings := __src.pairings, freeRoutines := __src.freeRoutines,
        nullRoutines := __src.nullRoutines, invalidBehavior := __src.invalidBehavior })
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownRules
) :=
CWE.MemoryReleaseExamples.unknown_contract_rules_are_not_empty_rules

theorem memory_release_unknown_pairings_are_not_a_default_family : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      (let __src := CWE.MemoryReleaseExamples.environment;
      { heap := __src.heap, rules := __src.rules, pairings := Option.none, freeRoutines := __src.freeRoutines,
        nullRoutines := __src.nullRoutines, invalidBehavior := __src.invalidBehavior })
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownPairings
) :=
CWE.MemoryReleaseExamples.unknown_pairings_are_not_a_default_family

theorem memory_release_unknown_free_family_is_explicit_error : (
(CWE.MemoryReleaseProtocol.release
      (let __src := CWE.MemoryReleaseExamples.environment;
      { heap := __src.heap, rules := __src.rules, pairings := __src.pairings, freeRoutines := Option.none,
        nullRoutines := __src.nullRoutines, invalidBehavior := __src.invalidBehavior })
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownFreeRoutines
) :=
CWE.MemoryReleaseExamples.unknown_free_family_is_explicit_error

theorem memory_release_unknown_null_policy_is_not_assumed_noop : (
(CWE.MemoryReleaseProtocol.release
      (let __src := CWE.MemoryReleaseExamples.environment;
      { heap := __src.heap, rules := __src.rules, pairings := __src.pairings, freeRoutines := __src.freeRoutines,
        nullRoutines := Option.none, invalidBehavior := __src.invalidBehavior })
      CWE.MemoryReleaseProtocol.initial
      { pointer := Option.some CWE.MemoryReleaseProtocol.Target.null, deallocator := 10, count := Option.none }).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownNullPolicy
) :=
CWE.MemoryReleaseExamples.unknown_null_policy_is_not_assumed_noop

theorem memory_release_unknown_callee_behavior_is_not_undefined : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      (let __src := CWE.MemoryReleaseExamples.environment;
      { heap := __src.heap, rules := __src.rules, pairings := __src.pairings, freeRoutines := __src.freeRoutines,
        nullRoutines := __src.nullRoutines, invalidBehavior := Option.none })
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownInvalidBehavior
) :=
CWE.MemoryReleaseExamples.unknown_callee_behavior_is_not_undefined

theorem memory_release_unknown_null_routine_is_not_approved_noop : (
(CWE.MemoryReleaseProtocol.release
      CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial
      { pointer := Option.some CWE.MemoryReleaseProtocol.Target.null, deallocator := 99, count := Option.none }).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.invalidCall
) :=
CWE.MemoryReleaseExamples.unknown_null_routine_is_not_approved_noop

theorem memory_release_wrong_base_is_not_same_buffer_provenance : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      {
        pointer :=
          Option.some
            (CWE.MemoryReleaseProtocol.Target.reference
              (let __src := CWE.MemoryReleaseExamples.pointer;
              { address := 101, lifetime := __src.lifetime, view := __src.view, cast := __src.cast })
              0),
        deallocator := 10, count := Option.none }).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.wrongBase
) :=
CWE.MemoryReleaseExamples.wrong_base_is_not_same_buffer_provenance

theorem memory_release_unrelated_pointer_is_not_an_interior_pointer : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      {
        pointer :=
          Option.some
            (CWE.MemoryReleaseProtocol.Target.reference
              (let __src := CWE.MemoryReleaseExamples.pointer;
              { address := __src.address, lifetime := 99, view := __src.view, cast := __src.cast })
              1),
        deallocator := 10, count := Option.none }).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownOrigin
) :=
CWE.MemoryReleaseExamples.unrelated_pointer_is_not_an_interior_pointer

theorem memory_release_beyond_known_buffer_is_explicit_error : (
(CWE.MemoryReleaseProtocol.uncheckedRelease
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.malloc)
      (CWE.MemoryReleaseExamples.request 10 99)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.outsideBuffer
) :=
CWE.MemoryReleaseExamples.beyond_known_buffer_is_explicit_error

theorem memory_release_unknown_memory_after_undefined_is_not_a_known_old_heap : (
(CWE.MemoryReleaseProtocol.release
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.environment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst
      (CWE.MemoryReleaseExamples.request 10 0)).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownHeapState
) :=
CWE.MemoryReleaseExamples.unknown_memory_after_undefined_is_not_a_known_old_heap

theorem memory_release_allocation_cannot_continue_from_unknown_heap : (
(CWE.MemoryReleaseProtocol.allocate
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.environment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst
      1 CWE.MemoryReleaseExamples.allocation).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownHeapState
) :=
CWE.MemoryReleaseExamples.allocation_cannot_continue_from_unknown_heap

theorem memory_release_initialization_cannot_continue_from_unknown_heap : (
(CWE.MemoryReleaseProtocol.initializeResource
      CWE.MemoryReleaseExamples.environment
      (CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.environment
          (CWE.MemoryReleaseExamples.originState CWE.MemoryReleaseExamples.Scenario.stack)
          (CWE.MemoryReleaseExamples.request 10 0)).fst
      CWE.MemoryReleaseProtocol.AutomaticStorage.stack 2 CWE.MemoryReleaseExamples.allocation).snd =
  CWE.MemoryReleaseProtocol.Result.refused CWE.MemoryReleaseProtocol.Failure.unknownHeapState
) :=
CWE.MemoryReleaseExamples.initialization_cannot_continue_from_unknown_heap

theorem memory_release_absent_observation_is_not_undefined : (
∀
  (history : List CWE.MemoryReleaseProtocol.Failure),
  CWE.MemoryReleaseExamples.stackContext.observeOutcome Option.none history =
    (Except.error CWE.MemoryReleaseProtocol.Failure.unknownOutcome,
      history ++ [CWE.MemoryReleaseProtocol.Failure.unknownOutcome])
) :=
CWE.MemoryReleaseExamples.absent_observation_is_not_undefined

theorem memory_release_known_undefined_observation_is_retained_as_known : (
∀
  (history : List CWE.MemoryReleaseProtocol.Failure),
  CWE.MemoryReleaseExamples.stackContext.observeOutcome (Option.some CWE.MemoryReleaseProtocol.Outcome.undefined)
      history =
    (Except.ok CWE.MemoryReleaseProtocol.Outcome.undefined, history)
) :=
CWE.MemoryReleaseExamples.known_undefined_observation_is_retained_as_known

theorem memory_release_known_error_observation_is_retained_as_known : (
∀
  (history : List CWE.MemoryReleaseProtocol.Failure),
  CWE.MemoryReleaseExamples.errorContext.observeOutcome
      (Option.some (CWE.MemoryReleaseProtocol.Outcome.returnedError CWE.MemoryReleaseProtocol.Failure.invalidCall))
      history =
    (Except.ok (CWE.MemoryReleaseProtocol.Outcome.returnedError CWE.MemoryReleaseProtocol.Failure.invalidCall), history)
) :=
CWE.MemoryReleaseExamples.known_error_observation_is_retained_as_known

theorem memory_release_false_success_observation_is_retained_error : (
∀
  (history : List CWE.MemoryReleaseProtocol.Failure),
  CWE.MemoryReleaseExamples.errorContext.observeOutcome (Option.some CWE.MemoryReleaseProtocol.Outcome.freed) history =
    (Except.error CWE.MemoryReleaseProtocol.Failure.inconsistentOutcome,
      history ++ [CWE.MemoryReleaseProtocol.Failure.inconsistentOutcome])
) :=
CWE.MemoryReleaseExamples.false_success_observation_is_retained_error

theorem memory_release_address_reuse_has_new_origin_and_allocator : (
CWE.MemoryReleaseExamples.reusedOriginal.original.address =
    (CWE.MemoryReleaseExamples.original CWE.MemoryReleaseExamples.Scenario.malloc).original.address ∧
  CWE.MemoryReleaseExamples.reusedOriginal.original.lifetime ≠
      (CWE.MemoryReleaseExamples.original CWE.MemoryReleaseExamples.Scenario.malloc).original.lifetime ∧
    CWE.MemoryReleaseExamples.reusedOriginal.allocator ≠
      (CWE.MemoryReleaseExamples.original CWE.MemoryReleaseExamples.Scenario.malloc).allocator
) :=
CWE.MemoryReleaseExamples.address_reuse_has_new_origin_and_allocator

theorem memory_release_valid_release_after_reuse_has_real_effect : (
(CWE.MemoryReleaseProtocol.release
        CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseExamples.reusedState
        CWE.MemoryReleaseExamples.reusedRequest).snd =
    CWE.MemoryReleaseProtocol.Result.invoked CWE.MemoryReleaseExamples.reusedInvocation ∧
  Option.map CWE.TypedResourceProtocol.Resource.live
      (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseExamples.reusedState
                CWE.MemoryReleaseExamples.reusedRequest).fst.heap.resources.head? =
    Option.some Bool.false
) :=
CWE.MemoryReleaseExamples.valid_release_after_reuse_has_real_effect

theorem memory_release_correct_new_instance_release_is_not_invalid : (
¬CWE.InvalidMemoryRelease
    CWE.MemoryReleaseExamples.reusedContext.model 2 CWE.MemoryReleaseExamples.reusedInvocation
) :=
CWE.MemoryReleaseExamples.correct_new_instance_release_is_not_invalid

theorem memory_release_old_origin_does_not_bind_new_instance : (
¬CWE.MemoryReleaseExamples.reusedContext.model.origin
    1 0 1
) :=
CWE.MemoryReleaseExamples.old_origin_does_not_bind_new_instance

theorem memory_release_stale_reference_is_an_actual_invalid_call : (
CWE.InvalidMemoryRelease
  CWE.MemoryReleaseExamples.staleContext.model 0 CWE.MemoryReleaseExamples.staleContext.execution
) :=
CWE.MemoryReleaseExamples.stale_reference_is_an_actual_invalid_call

theorem memory_release_stale_pointer_cannot_borrow_replacement_allocator : (
¬CWE.MismatchedMemoryRelease
    CWE.MemoryReleaseExamples.staleContext.model 0 CWE.MemoryReleaseExamples.staleContext.execution
) :=
CWE.MemoryReleaseExamples.stale_pointer_cannot_borrow_replacement_allocator

theorem memory_release_stale_guard_refusal_is_not_actual_release : (
(CWE.MemoryReleaseProtocol.release
        CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseExamples.reusedState
        (CWE.MemoryReleaseExamples.request 10 0)).snd =
    CWE.MemoryReleaseProtocol.Result.refused
      (CWE.MemoryReleaseProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.staleLifetime) ∧
  (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseExamples.reusedState
          (CWE.MemoryReleaseExamples.request 10 0)).fst.calls =
    CWE.MemoryReleaseExamples.reusedState.calls
) :=
CWE.MemoryReleaseExamples.stale_guard_refusal_is_not_actual_release

theorem memory_release_checked_actual_call_is_approved : (
∀ {environment : CWE.MemoryReleaseProtocol.Environment}
  {state : CWE.MemoryReleaseProtocol.State} {request : CWE.MemoryReleaseProtocol.Request}
  {call : CWE.MemoryReleaseProtocol.Invocation},
  (CWE.MemoryReleaseProtocol.release environment state request).snd = CWE.MemoryReleaseProtocol.Result.invoked call →
    CWE.MemoryReleaseProtocol.CallApproved environment state request
) :=
CWE.MemoryReleaseProtocol.checked_actual_call_is_approved

theorem memory_release_checked_context_excludes_invalidMemoryRelease : (
∀
  {environment : CWE.MemoryReleaseProtocol.Environment}
  (context : CWE.MemoryReleaseProtocol.CallContext CWE.TypedResourceProtocol.Mode.checked environment) (original : Nat)
  (attempt : CWE.MemoryReleaseProtocol.Invocation), ¬CWE.InvalidMemoryRelease context.model original attempt
) :=
CWE.MemoryReleaseProtocol.checked_context_excludes_invalidMemoryRelease

end VulnologyTests.Proofs.MemoryRelease
