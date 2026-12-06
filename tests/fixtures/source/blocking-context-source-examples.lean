namespace SourceBlockingContextExamples

open CWE CWE.SynchronizationRuntime CWE.BlockingContext SourceBlockingContext

abbrev request : Request := ⟨1322,CWE.BlockingContextExamples.task,⟨7,11⟩⟩
abbrev design : Design := CWE.BlockingContextExamples.inlineDesign
def seed : Machine := execute .reference request.task [.second,.second] (initial request.cells)
abbrev history : List Audit := [⟨some 1200,some 30,some .second,.advanced⟩,
  ⟨some 1201,some 31,none,.error .unsupportedActor⟩]
def ordinary : Input := ⟨request,design,[0],seed,history⟩
def late : Input := ⟨request,design,[0,99,1],seed,history⟩
def «partial» : Machine := (step .atomic request.task .first seed).2
def halted : Input := ⟨request,design,[],CWE.BlockingContextExamples.oldBlocked,history⟩
def worker : Input := ⟨CWE.BlockingContextExamples.request,CWE.BlockingContextExamples.workerDesign,[0],
  CWE.BlockingContextExamples.externalHolds,history⟩

theorem actual_atomic_work_keeps_prior_external_effect :
    ordinary.initial.cells.primary = 8 ∧ ordinary.initial.clock = 2 ∧ ordinary.initial.trace.length = 2 ∧
    ordinary.initial.second.held = some .primary ∧
    (atomic.perform ordinary).evaluation.outcome = .executed «partial» ∧ «partial».cells.primary = 9 ∧
    «partial».trace = seed.trace ++ [⟨2,.first,some (.atomicIncrement .primary),.advanced,none,none⟩] := by decide

theorem first_error_preserves_all_original_partial_state_and_raw_caller :
    (atomic.perform late).evaluation.outcome = .error .unsupportedActor (some «partial») ∧
    «partial».failure = none ∧ (atomic.perform late).source = late ∧
    (atomic.perform late).source.schedule = [0,99,1] ∧
    (atomic.perform late).evaluation.audit = history ++
      [⟨some 1322,some 2,some .first,.advanced⟩,⟨some 1322,some 3,none,.error .unsupportedActor⟩] := by decide

theorem legacy_halted_empty_preserves_failure_and_history :
    (atomic.perform halted).evaluation = ⟨.executed halted.initial,history⟩ ∧
    halted.initial.failure = some .unsupportedPrimitive ∧
    (atomic.perform halted).source = halted := by decide

theorem genuine_worker_placement_keeps_actual_blocking_call :
    (synchronous.perform worker).evaluation.outcome = .executed CWE.BlockingContextExamples.workerBlocked ∧
    (synchronous.perform worker).source.design.placement = .worker ∧
    (CWE.BlockingContextExamples.workerBlocked.trace.getLast?.map Record.actor) = some .first ∧
    (CWE.BlockingContextExamples.workerBlocked.trace.getLast?.map Record.status) = some .blocked ∧
    ¬ BlockingCodeInNonblockingContext
      (SourceBlockingContext.interpretation synchronous worker.request.task) worker.design worker.initial := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact worker_offload_excludes_1322 _ _ _ _ _ (by decide)

end SourceBlockingContextExamples
