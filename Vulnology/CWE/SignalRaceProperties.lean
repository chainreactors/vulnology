import Vulnology.CWE.SignalRaceCWE364
import Vulnology.CWE.RaceExecution
import Vulnology.CWE.SignalRaceInterpretation

namespace CWE.SignalRaceRuntime

def LocalCode (code : List Operation) : Prop :=
  ∀ operation, operation ∈ code → operation = .localAction ∨ operation = .returnToCaller
def LocalFrames : List Frame → Prop
  | [] => True
  | frame :: rest => LocalCode frame.code ∧ LocalFrames rest
def LocalState (state : Machine) : Prop := LocalFrames state.frames ∧ state.working = []

theorem local_code_tail {operation rest} (good : LocalCode (operation :: rest)) : LocalCode rest := by
  intro other member
  exact good other (List.Mem.tail _ member)

theorem local_operation_preserves_state {config state frame rest operation remaining}
    (frames : state.frames = frame :: rest) (work : state.working = [])
    (frameGood : LocalCode frame.code) (tailGood : LocalFrames rest) (remainingGood : LocalCode remaining)
    (allowedOperation : operation = .localAction ∨ operation = .returnToCaller) :
    LocalState (executeOperation config state frame rest operation remaining).2 := by
  have unchanged : LocalState state := ⟨by rw [frames]; exact ⟨frameGood, tailGood⟩, work⟩
  rcases allowedOperation with operationIsLocal | operationReturns
  · subst operation
    exact ⟨⟨remainingGood, tailGood⟩, work⟩
  · subst operation
    cases saved : frame.returnTo with
    | none => simpa [executeOperation, saved] using unchanged
    | some context =>
      cases context with
      | escape target => simpa [executeOperation, saved] using unchanged
      | frame activation =>
        cases rest with
        | nil => simpa [executeOperation, saved] using unchanged
        | cons caller older =>
          by_cases same : caller.activation = activation
          · simpa [executeOperation, saved, same, LocalState] using And.intro tailGood work
          · simpa [executeOperation, saved, same] using unchanged

theorem active_step_preserves_local_state {config state event}
    (handlersLocal : ∀ handler, LocalCode (config.code handler)) (good : LocalState state) :
    LocalState (activeStep config state event) := by
  cases event with
  | unsupported opcode => exact good
  | deliver raw =>
    cases decoded : decodeSignal raw with
    | error reason => simpa [activeStep, decoded] using good
    | ok signal =>
      cases associated : config.association signal with
      | none => simpa [activeStep, decoded, associated] using good
      | some handler =>
        by_cases masked : state.masked = true
        · simpa [activeStep, decoded, associated, masked] using good
        · by_cases guarded : config.entryPolicy handler = .guardOnce ∧ 0 < entryCount state config.scope handler
          · simpa [activeStep, decoded, associated, masked, guarded] using good
          · cases frames : state.frames with
            | nil => simpa [activeStep, decoded, associated, masked, guarded, frames] using good
            | cons caller rest =>
              have afterGood : LocalState { state with
                  frames := ⟨state.nextInvocation, .handler handler signal, config.code handler,
                    some (.frame caller.activation)⟩ :: state.frames
                  nextInvocation := state.nextInvocation + 1
                  entries := state.entries ++ [⟨state.nextInvocation, handler, signal, .frame caller.activation, config.scope⟩] } :=
                ⟨⟨handlersLocal handler, good.1⟩, good.2⟩
              by_cases exceeded : config.entryPolicy handler = .assertOnce ∧ 0 < entryCount state config.scope handler
              · simpa [activeStep, decoded, associated, masked, guarded, frames, exceeded, LocalState, record] using afterGood
              · simpa [activeStep, decoded, associated, masked, guarded, frames, exceeded, LocalState, record] using afterGood
  | run activation =>
    cases frames : state.frames with
    | nil => simpa [activeStep, frames] using good
    | cons frame rest =>
      have safeFrames : LocalCode frame.code ∧ LocalFrames rest := by simpa [frames, LocalFrames] using good.1
      by_cases wrong : frame.activation ≠ activation
      · simpa [activeStep, frames, wrong] using good
      · cases code : frame.code with
        | nil => simpa [activeStep, frames, wrong, code] using good
        | cons operation remaining =>
          have safeCode : LocalCode (operation :: remaining) := by simpa [code] using safeFrames.1
          have allowedOperation := safeCode operation (List.Mem.head _)
          have nextGood := local_operation_preserves_state (config := config) frames good.2 safeFrames.1 safeFrames.2
            (local_code_tail safeCode) allowedOperation
          simpa [activeStep, frames, wrong, code, record] using nextGood

theorem step_preserves_local_state {config state event}
    (handlersLocal : ∀ handler, LocalCode (config.code handler)) (good : LocalState state) :
    LocalState (step config state event) := by
  cases failed : state.failure with
  | some reason => simpa [step, failed] using good
  | none => simpa [step, failed] using active_step_preserves_local_state handlersLocal good

theorem local_state_excludes_timing {config}
    (regularLocal : LocalCode config.regularCode)
    (handlersLocal : ∀ handler, LocalCode (config.code handler)) :
    ¬ SignalTimingRace (execution config) (timing config) (initial config) := by
  rintro ⟨events, before, delivery, entered, between, active, _, _, _, _, _, interrupted,
    resource, _, run, move, _, _, _, later, _, _, sensitive, _⟩
  have start : LocalState (initial config) := ⟨⟨regularLocal, trivial⟩, rfl⟩
  have preserves : ∀ before event after, Step config before event after → LocalState before → LocalState after := by
    intro before event after moved safe
    change after = step config before event at moved
    rw [moved]
    exact step_preserves_local_state handlersLocal safe
  have earlierGood := TransitionSystem.invariant preserves start run
  have enteredGood := preserves before delivery entered move earlierGood
  have activeGood := TransitionSystem.invariant preserves enteredGood later
  change (⟨interrupted, resource⟩ : Work) ∈ active.working at sensitive
  rw [activeGood.2] at sensitive
  cases sensitive

theorem no_associations_excludes_race {config}
    (absent : ∀ signal, config.association signal = none) :
    ¬ SignalHandlerRace (execution config) (timing config) (control config) (cardinality config) (initial config) := by
  apply no_signal_deliveries_excludes_race
  intro before event after handler signal invocation interrupted arrived
  have associated := arrived.2.1
  rw [absent signal] at associated
  cases associated

theorem unrestricted_cardinality_excluded {config} (initialState : Machine)
    (entries : ∀ handler, config.entryPolicy handler = .unrestricted)
    (effects : ∀ handler, config.onceEffect handler = none) :
    ¬ SignalCardinalityRace (execution config) (cardinality config) initialState := by
  apply no_cardinality_requirement_excludes_cardinalityRace
  intro handler scope subject
  cases subject with
  | handlerEntry => simp [cardinality, entries handler]
  | effect resource => simp [cardinality, effects handler]

theorem local_program_all_schedules_safe {config}
    (regularLocal : LocalCode config.regularCode)
    (handlersLocal : ∀ handler, LocalCode (config.code handler))
    (escapesAllowed : config.returnPolicy = .mayEscape)
    (entries : ∀ handler, config.entryPolicy handler = .unrestricted)
    (effects : ∀ handler, config.onceEffect handler = none) :
    ¬ SignalHandlerRace (execution config) (timing config) (control config) (cardinality config) (initial config) := by
  apply all_signal_contracts_preserved_excludes_race
  · exact local_state_excludes_timing regularLocal handlersLocal
  · apply no_return_requirement_excludes_returnRace
    intro context
    simp [control, escapesAllowed]
  · exact unrestricted_cardinality_excluded _ entries effects

theorem halted_step_preserves_actual_state (config state event reason) (halted : state.failure = some reason) :
    step config state event = state := by simp [step, halted]

theorem active_step_preserves_history (config state event) :
    ∃ suffix, (activeStep config state event).trace = state.trace ++ suffix := by
  cases event <;> simp only [activeStep]
  all_goals repeat' first | exact ⟨_, rfl⟩ | split

theorem step_preserves_history (config state event) :
    ∃ suffix, (step config state event).trace = state.trace ++ suffix := by
  cases failed : state.failure with
  | some reason => exact ⟨[], by simp [step, failed]⟩
  | none => simpa [step, failed] using active_step_preserves_history config state event

end CWE.SignalRaceRuntime
