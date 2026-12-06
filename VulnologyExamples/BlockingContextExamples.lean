import Vulnology.CWE.BlockingContextInterpretation

namespace CWE.BlockingContextExamples

open SynchronizationRuntime BlockingContext

abbrev task : Task := ⟨.primary,.primary,true,true,true,true⟩
abbrev request : Request := ⟨1322,task,⟨0,0⟩⟩
abbrev inlineDesign : Design := ⟨.nonblocking,.singleLoopThread,.first,.inlineLoop⟩
abbrev workerDesign : Design := { inlineDesign with loopActor := .second, placement := .worker }
abbrev workerLabelOnly : Design := { inlineDesign with placement := .worker }
abbrev multiDesign : Design := { inlineDesign with threading := .multipleLoopThreads }
abbrev blockingAllowed : Design := { inlineDesign with progress := .blockingPermitted }

def externalHolds : Machine := (step .reference task .second (initial request.cells)).2
def inlineBlocked : Machine := (step .reference task .first externalHolds).2
def workerBlocked : Machine := (step .reference task .first externalHolds).2

theorem reference_has_feasible_blocking_capability :
    BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells) := by
  refine ⟨rfl,rfl,.reference,[.second],externalHolds,.first,inlineBlocked,rfl,
    execute_runs _ _ _ _,rfl,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,inlineBlocked.trace[1],rfl,rfl,
      (⟨.enterLocked .primary .primary,.inside⟩ : Instruction),rfl,rfl⟩
  · refine ⟨?_,rfl,inlineBlocked.trace[1],rfl,rfl,.primary,.primary,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,inlineBlocked.trace[1],rfl,rfl,
      (⟨.enterLocked .primary .primary,.inside⟩ : Instruction),rfl,rfl⟩

theorem real_block_is_a_new_original_operation :
    (step .reference task .first externalHolds).1 = .blocked ∧
    inlineBlocked.trace = externalHolds.trace ++ [⟨1,.first,some (.enterLocked .primary .primary),.blocked,none,none⟩] ∧
    inlineBlocked.first.phase = .start ∧ inlineBlocked.first.active = none ∧
    inlineBlocked.first.attempted = true ∧ inlineBlocked.second.held = some .primary ∧
    inlineBlocked.failure = none := by decide

theorem successful_serial_observation_does_not_disprove_capability :
    (perform .reference (some request) [0,0,0] []).outcome =
      .executed (execute .reference task [.first,.first,.first] (initial request.cells)) ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells) :=
  ⟨rfl,reference_has_feasible_blocking_capability⟩

theorem empty_observation_does_not_disprove_capability :
    (perform .reference (some request) [] []).outcome = .executed (initial request.cells) ∧
    (initial request.cells).trace = [] ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells) :=
  ⟨rfl,rfl,reference_has_feasible_blocking_capability⟩

theorem external_owner_is_not_a_second_event_loop_thread :
    inlineDesign.threading = .singleLoopThread ∧ inlineDesign.loopActor = .first ∧
    externalHolds.second.held = some .primary ∧ inlineBlocked.trace.map Record.actor = [.second,.first] := by decide

theorem worker_offload_keeps_actual_blocking_code :
    sourceActor ≠ workerDesign.loopActor ∧ workerDesign.loopActor = .second ∧
    (step .reference task .first externalHolds).1 = .blocked ∧
    blocks step .reference task workerDesign .reference externalHolds .first workerBlocked ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) workerDesign (initial request.cells) := by
  refine ⟨by decide,rfl,rfl,?_,worker_offload_excludes_1322 _ _ _ _ _ (by decide)⟩
  refine ⟨?_,rfl,workerBlocked.trace[1],rfl,rfl,.primary,.primary,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,workerBlocked.trace[1],rfl,rfl,
    (⟨.enterLocked .primary .primary,.inside⟩ : Instruction),rfl,rfl⟩

theorem worker_label_alone_cannot_hide_actual_inline_capability :
    workerLabelOnly.placement = .worker ∧ workerLabelOnly.loopActor = .first ∧
    BlockingCodeInNonblockingContext (interpretation step .reference task) workerLabelOnly (initial request.cells) :=
  ⟨rfl,rfl,reference_has_feasible_blocking_capability⟩

theorem single_actor_trace_does_not_establish_single_thread_design :
    (step .reference task .first { externalHolds with trace := [] }).2.trace.map Record.actor = [.first] ∧
    multiDesign.threading = .multipleLoopThreads ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) multiDesign externalHolds := by
  refine ⟨rfl,rfl,?_⟩
  exact missing_single_thread_design_excludes_1322 _ _ _ (by
    change ThreadModel.multipleLoopThreads ≠ ThreadModel.singleLoopThread
    decide)

theorem nonblocking_design_is_independent :
    blockingAllowed.threading = .singleLoopThread ∧
    ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) blockingAllowed externalHolds := by
  refine ⟨rfl,?_⟩
  exact missing_nonblocking_design_excludes_1322 _ _ _ (by
    change ProgressModel.blockingPermitted ≠ ProgressModel.nonblocking
    decide)

theorem atomic_actual_effect_does_not_block_under_contention :
    (step .atomic task .first externalHolds).1 = .advanced ∧
    (step .atomic task .first externalHolds).2.cells.primary = 1 ∧
    ((step .atomic task .first externalHolds).2.trace.getLast?.bind Record.operation) =
      some (.atomicIncrement .primary) := by decide

theorem atomic_safe_for_all_initial_states_and_schedules (task context state) :
    ¬ BlockingCodeInNonblockingContext (interpretation step .atomic task) context state :=
  atomic_all_states_and_schedules_safe task context state

theorem no_lock_program_safe_for_1322_all_initial_states (task context state) :
    ¬ BlockingCodeInNonblockingContext (interpretation step .missing task) context state :=
  missing_all_states_and_schedules_safe task context state

abbrev disabledTask : Task := { task with firstEnabled := false }

theorem disabled_syntactic_lock_is_not_a_real_invocation :
    instruction .reference .first .primary .start = some ⟨.enterLocked .primary .primary,.inside⟩ ∧
    (step .reference disabledTask .first externalHolds).1 = .error .inactiveParticipant ∧
    ((step .reference disabledTask .first externalHolds).2.trace.getLast?.bind Record.operation) = none := by decide

def oldBlocked : Machine := { inlineBlocked with failure := some .unsupportedPrimitive }

theorem old_blocked_record_cannot_be_reattributed (actor) :
    step .reference task actor oldBlocked = (.error .unsupportedPrimitive,oldBlocked) ∧
    ¬ invoked .reference task inlineDesign .reference oldBlocked actor oldBlocked :=
  ⟨halted_step_has_no_effect _ _ _ _ _ rfl,halted_does_not_invoke _ _ _ _ _ _ _ _ rfl⟩

theorem legacy_empty_schedule_preserves_failure_without_new_invocation (history) :
    runSchedule .reference request [] oldBlocked history = ⟨.executed oldBlocked,history⟩ ∧
    oldBlocked.failure = some .unsupportedPrimitive ∧ oldBlocked.trace = inlineBlocked.trace := ⟨rfl,rfl,rfl⟩

theorem raw_invalid_actor_retains_exact_partial_state_and_error (history) :
    runSchedule .reference request [99,0] externalHolds history =
      ⟨.error .unsupportedActor (some externalHolds),
        history ++ [⟨some 1322,some 1,none,.error .unsupportedActor⟩]⟩ := rfl

theorem missing_design_is_logged (history) :
    observeDesign 1322 inlineDesign none history =
      (.error .unknownDesign,history ++ [(1322,.error .unknownDesign)]) := rfl

theorem missing_thread_model_is_logged (history) :
    observeDesign 1322 inlineDesign (some ⟨some .nonblocking,none,some .first,some .inlineLoop⟩) history =
      (.error .unknownThreadModel,history ++ [(1322,.error .unknownThreadModel)]) := rfl

theorem missing_progress_model_is_logged (history) :
    observeDesign 1322 inlineDesign (some ⟨none,some .singleLoopThread,some .first,some .inlineLoop⟩) history =
      (.error .unknownProgressModel,history ++ [(1322,.error .unknownProgressModel)]) := rfl

theorem missing_loop_actor_is_logged (history) :
    observeDesign 1322 inlineDesign (some ⟨some .nonblocking,some .singleLoopThread,none,some .inlineLoop⟩) history =
      (.error .unknownLoopActor,history ++ [(1322,.error .unknownLoopActor)]) := rfl

theorem missing_placement_is_logged (history) :
    observeDesign 1322 inlineDesign (some ⟨some .nonblocking,some .singleLoopThread,some .first,none⟩) history =
      (.error .unknownPlacement,history ++ [(1322,.error .unknownPlacement)]) := rfl

theorem worker_label_cannot_replace_actual_inline_context (history) :
    observeDesign 1322 inlineDesign (some (observedDesign workerDesign)) history =
      (.error .designMismatch,history ++ [(1322,.error .designMismatch)]) := rfl

theorem correct_design_observation_is_exact (history) :
    observeDesign 1322 inlineDesign (some (observedDesign inlineDesign)) history =
      (.ok inlineDesign,history ++ [(1322,.ok ())]) := rfl

end CWE.BlockingContextExamples
