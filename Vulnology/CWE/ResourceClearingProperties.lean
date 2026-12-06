import Vulnology.CWE.ResourceClearingRuntime
import Vulnology.CWE.ResourceClearingInterpretation

namespace CWE.ResourceClearingRuntime

theorem clear_full_writes_every_cell (words : List Int) :
    MemoryClearing.clearPrefix 0 words.length words = List.replicate words.length 0 :=
  MemoryClearing.clearPrefix_full 0 words

/-- Standard EStateM bind preserves both the first error and the very partial
machine returned by the failing primitive. No continuation executes. -/
theorem first_error_keeps_partial_machine {Value Next : Type}
    (first : Action Value) (continuation : Value → Action Next)
    (state retained : Machine) (reason : Failure)
    (failed : first state = .error reason retained) :
    EStateM.bind first continuation state = .error reason retained := by
  simp [EStateM.bind,failed]

theorem dispatch_records_real_partial_failure (program policy state command retained reason)
    (failed : perform program policy command state.toMachine = .error reason retained) :
    dispatch program policy state command =
      (failure ⟨retained,state.errors⟩ reason,some reason) := by simp [dispatch,failed]

theorem every_error_is_appended (program policy state command) :
    (dispatch program policy state command).1.errors =
      state.errors ++ (dispatch program policy state command).2.toList := by
  simp only [dispatch]
  split <;> simp [failure]

theorem drive_stops_at_first_error (program policy state command rest reason)
    (failed : (dispatch program policy state command).2 = some reason) :
    drive program policy state (command :: rest) =
      ((dispatch program policy state command).1,some reason) := by simp [drive,driveWith,failed]

theorem drive_has_real_first_failure_run (program policy commands state)
    (clean : state.errors = []) :
    ∃ events, TransitionSystem.Runs (Step program policy)
      state events (drive program policy state commands).1 := by
  induction commands generalizing state with
  | nil => exact ⟨[],.nil _⟩
  | cons command rest ih =>
      cases result : (dispatch program policy state command).2 with
      | some reason =>
          refine ⟨[command],?_⟩
          simpa only [drive,driveWith,result] using
            (TransitionSystem.Runs.cons
              (show Step program policy state command (dispatch program policy state command).1 from ⟨clean,rfl⟩)
              (.nil _))
      | none =>
          have nextClean : (dispatch program policy state command).1.errors = [] := by
            rw [every_error_is_appended,result,clean]
            rfl
          obtain ⟨events,actual⟩ := ih _ nextClean
          refine ⟨command :: events,?_⟩
          simpa only [drive,driveWith,result] using
            (TransitionSystem.Runs.cons
              (show Step program policy state command (dispatch program policy state command).1 from ⟨clean,rfl⟩) actual)

theorem no_action_after_first_error (program policy state command after)
    (errorPresent : state.errors ≠ []) : ¬ Step program policy state command after :=
  fun actual => errorPresent actual.1

theorem complete_history (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    execute operation request history =
      (operation request,history ++ [⟨request.occurrence,operation request⟩]) := rfl

theorem no_release_event_excludes_226 (program policy commands)
    (noneReleased : ∀ boundary, Event.released boundary ∉ (execution program policy commands).state.trace)
    (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel program policy commands) occurrence := by
  rintro ⟨resource,information,_,boundary,_⟩
  rcases boundary with ⟨actual,present,_,_⟩ | impossible
  · exact noneReleased actual present
  · exact impossible

theorem no_realloc_event_excludes_244 (program policy commands)
    (noneCalled : ∀ call, Event.realloc call ∉ (execution program policy commands).state.trace)
    (occurrence : Nat) :
    ¬ SensitiveHeapBufferReallocation (reallocationModel program policy commands) occurrence := by
  rintro ⟨resource,information,_,_,call,present,_,_⟩
  exact noneCalled call present

theorem public_boundaries_exclude_226 (program policy commands)
    (public : ∀ boundary, Event.released boundary ∈ (execution program policy commands).state.trace →
      ∀ information ∈ boundary.resource.words, sensitivity policy information ≠ .ok true)
    (occurrence : Nat) :
    ¬ SensitiveInformationNotClearedBeforeReuse (clearingModel program policy commands) occurrence := by
  rintro ⟨resource,information,⟨_,produced,contains,sensitive⟩,_,_⟩
  obtain ⟨boundary,present,_,same⟩ := produced
  exact public boundary present information (by simpa only [same] using contains) sensitive

end CWE.ResourceClearingRuntime
