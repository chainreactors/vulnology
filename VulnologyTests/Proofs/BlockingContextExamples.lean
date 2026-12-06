import VulnologyExamples.BlockingContextExamples

namespace VulnologyTests.Proofs.BlockingContextExamples

theorem blocking_context_reference_has_feasible_blocking_capability : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells)
) :=
CWE.BlockingContextExamples.reference_has_feasible_blocking_capability

theorem blocking_context_real_block_is_a_new_original_operation : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (step .reference task .first externalHolds).1 = .blocked ∧
    inlineBlocked.trace = externalHolds.trace ++ [⟨1,.first,some (.enterLocked .primary .primary),.blocked,none,none⟩] ∧
    inlineBlocked.first.phase = .start ∧ inlineBlocked.first.active = none ∧
    inlineBlocked.first.attempted = true ∧ inlineBlocked.second.held = some .primary ∧
    inlineBlocked.failure = none
) :=
CWE.BlockingContextExamples.real_block_is_a_new_original_operation

theorem blocking_context_successful_serial_observation_does_not_disprove_capability : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (perform .reference (some request) [0,0,0] []).outcome =
      .executed (execute .reference task [.first,.first,.first] (initial request.cells)) ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells)
) :=
CWE.BlockingContextExamples.successful_serial_observation_does_not_disprove_capability

theorem blocking_context_empty_observation_does_not_disprove_capability : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (perform .reference (some request) [] []).outcome = .executed (initial request.cells) ∧
    (initial request.cells).trace = [] ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells)
) :=
CWE.BlockingContextExamples.empty_observation_does_not_disprove_capability

theorem blocking_context_external_owner_is_not_a_second_event_loop_thread : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in inlineDesign.threading = .singleLoopThread ∧ inlineDesign.loopActor = .first ∧
    externalHolds.second.held = some .primary ∧ inlineBlocked.trace.map Record.actor = [.second,.first]
) :=
CWE.BlockingContextExamples.external_owner_is_not_a_second_event_loop_thread

theorem blocking_context_worker_offload_keeps_actual_blocking_code : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in sourceActor ≠ workerDesign.loopActor ∧ workerDesign.loopActor = .second ∧
    (step .reference task .first externalHolds).1 = .blocked ∧
    blocks step .reference task workerDesign .reference externalHolds .first workerBlocked ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) workerDesign (initial request.cells)
) :=
CWE.BlockingContextExamples.worker_offload_keeps_actual_blocking_code

theorem blocking_context_worker_label_alone_cannot_hide_actual_inline_capability : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in workerLabelOnly.placement = .worker ∧ workerLabelOnly.loopActor = .first ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) workerLabelOnly (initial request.cells)
) :=
CWE.BlockingContextExamples.worker_label_alone_cannot_hide_actual_inline_capability

theorem blocking_context_single_actor_trace_does_not_establish_single_thread_design : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (step .reference task .first { externalHolds with trace := [] }).2.trace.map Record.actor = [.first] ∧
    multiDesign.threading = .multipleLoopThreads ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) multiDesign externalHolds
) :=
CWE.BlockingContextExamples.single_actor_trace_does_not_establish_single_thread_design

theorem blocking_context_nonblocking_design_is_independent : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in blockingAllowed.threading = .singleLoopThread ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) blockingAllowed externalHolds
) :=
CWE.BlockingContextExamples.nonblocking_design_is_independent

theorem blocking_context_atomic_actual_effect_does_not_block_under_contention : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (step .atomic task .first externalHolds).1 = .advanced ∧
    (step .atomic task .first externalHolds).2.cells.primary = 1 ∧
    ((step .atomic task .first externalHolds).2.trace.getLast?.bind Record.operation) =
      some (.atomicIncrement .primary)
) :=
CWE.BlockingContextExamples.atomic_actual_effect_does_not_block_under_contention

theorem blocking_context_atomic_safe_for_all_initial_states_and_schedules : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (task context state), ¬ BlockingCodeInNonblockingContext (interpretation step .atomic task) context state
) :=
CWE.BlockingContextExamples.atomic_safe_for_all_initial_states_and_schedules

theorem blocking_context_no_lock_program_safe_for_1322_all_initial_states : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (task context state), ¬ BlockingCodeInNonblockingContext (interpretation step .missing task) context state
) :=
CWE.BlockingContextExamples.no_lock_program_safe_for_1322_all_initial_states

theorem blocking_context_disabled_syntactic_lock_is_not_a_real_invocation : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in instruction .reference .first .primary .start = some ⟨.enterLocked .primary .primary,.inside⟩ ∧
    (step .reference disabledTask .first externalHolds).1 = .error .inactiveParticipant ∧
    ((step .reference disabledTask .first externalHolds).2.trace.getLast?.bind Record.operation) = none
) :=
CWE.BlockingContextExamples.disabled_syntactic_lock_is_not_a_real_invocation

theorem blocking_context_old_blocked_record_cannot_be_reattributed : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (actor), step .reference task actor oldBlocked = (.error .unsupportedPrimitive,oldBlocked) ∧
    ¬ invoked .reference task inlineDesign .reference oldBlocked actor oldBlocked
) :=
CWE.BlockingContextExamples.old_blocked_record_cannot_be_reattributed

theorem blocking_context_legacy_empty_schedule_preserves_failure_without_new_invocation : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), runSchedule .reference request [] oldBlocked history = ⟨.executed oldBlocked,history⟩ ∧
    oldBlocked.failure = some .unsupportedPrimitive ∧ oldBlocked.trace = inlineBlocked.trace
) :=
CWE.BlockingContextExamples.legacy_empty_schedule_preserves_failure_without_new_invocation

theorem blocking_context_raw_invalid_actor_retains_exact_partial_state_and_error : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), runSchedule .reference request [99,0] externalHolds history =
      ⟨.error .unsupportedActor (some externalHolds),
        history ++ [⟨some 1322,some 1,none,.error .unsupportedActor⟩]⟩
) :=
CWE.BlockingContextExamples.raw_invalid_actor_retains_exact_partial_state_and_error

theorem blocking_context_missing_design_is_logged : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign none history =
      (.error .unknownDesign,history ++ [(1322,.error .unknownDesign)])
) :=
CWE.BlockingContextExamples.missing_design_is_logged

theorem blocking_context_missing_thread_model_is_logged : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some ⟨some .nonblocking,none,some .first,some .inlineLoop⟩) history =
      (.error .unknownThreadModel,history ++ [(1322,.error .unknownThreadModel)])
) :=
CWE.BlockingContextExamples.missing_thread_model_is_logged

theorem blocking_context_missing_progress_model_is_logged : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some ⟨none,some .singleLoopThread,some .first,some .inlineLoop⟩) history =
      (.error .unknownProgressModel,history ++ [(1322,.error .unknownProgressModel)])
) :=
CWE.BlockingContextExamples.missing_progress_model_is_logged

theorem blocking_context_missing_loop_actor_is_logged : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some ⟨some .nonblocking,some .singleLoopThread,none,some .inlineLoop⟩) history =
      (.error .unknownLoopActor,history ++ [(1322,.error .unknownLoopActor)])
) :=
CWE.BlockingContextExamples.missing_loop_actor_is_logged

theorem blocking_context_missing_placement_is_logged : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some ⟨some .nonblocking,some .singleLoopThread,some .first,none⟩) history =
      (.error .unknownPlacement,history ++ [(1322,.error .unknownPlacement)])
) :=
CWE.BlockingContextExamples.missing_placement_is_logged

theorem blocking_context_worker_label_cannot_replace_actual_inline_context : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some (observedDesign workerDesign)) history =
      (.error .designMismatch,history ++ [(1322,.error .designMismatch)])
) :=
CWE.BlockingContextExamples.worker_label_cannot_replace_actual_inline_context

theorem blocking_context_correct_design_observation_is_exact : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ∀ (history), observeDesign 1322 inlineDesign (some (observedDesign inlineDesign)) history =
      (.ok inlineDesign,history ++ [(1322,.ok ())])
) :=
CWE.BlockingContextExamples.correct_design_observation_is_exact

end VulnologyTests.Proofs.BlockingContextExamples
