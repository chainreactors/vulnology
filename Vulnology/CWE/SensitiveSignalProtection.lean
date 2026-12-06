import Vulnology.Mod.SensitiveSignalHandler
import Vulnology.Mod.SignalRaceRuntime
import Vulnology.CWE.SensitiveSignalRuntime

namespace CWE.SensitiveSignalRuntime

open SignalRaceRuntime

abbrev safeFirstCode : List Operation :=
  [.localAction, .mask, .beginShared .primary, .finishShared .primary, .unmask, .returnToCaller]
abbrev beforeCriticalCode : List Operation :=
  [.beginShared .primary, .finishShared .primary, .unmask, .returnToCaller]
abbrev duringCriticalCode : List Operation := [.finishShared .primary, .unmask, .returnToCaller]
abbrev afterCriticalCode : List Operation := [.unmask, .returnToCaller]
abbrev safeSecondCode : List Operation := [.observe .primary, .returnToCaller]
abbrev protectedProgram : Config :=
  ⟨90, some .first, some .second, safeFirstCode, safeSecondCode, [],
    .unrestricted, .unrestricted, none, none, .mustResume⟩

def InterruptibleCode (code : List Operation) : Prop :=
  code = [] ∨ code = safeFirstCode ∨ code = [.mask, .beginShared .primary, .finishShared .primary, .unmask, .returnToCaller] ∨
    code = [.returnToCaller] ∨ code = safeSecondCode
def InterruptibleFrames : List Frame → Prop
  | [] => True
  | frame :: rest => InterruptibleCode frame.code ∧ InterruptibleFrames rest

/-- Only the top activation can own the protected middle phase. Every suspended
frame is in a safe prefix/suffix. This links actual code phase, mask and work,
instead of assuming a mask is present whenever protection would be useful. -/
def ProtectedShape (state : Machine) : Prop :=
  (state.masked = false ∧ state.working = [] ∧ InterruptibleFrames state.frames) ∨
  ∃ frame rest, state.frames = frame :: rest ∧ InterruptibleFrames rest ∧ state.masked = true ∧
    ((frame.code = beforeCriticalCode ∧ state.working = []) ∨
      (frame.code = duringCriticalCode ∧ state.working = [⟨.frame frame.activation, .primary⟩]) ∨
      (frame.code = afterCriticalCode ∧ state.working = []))

theorem protected_shape_work_is_masked {state} (good : ProtectedShape state)
    {owner resource} (active : (⟨owner, resource⟩ : Work) ∈ state.working) : state.masked = true := by
  rcases good with ⟨_, empty, _⟩ | ⟨_, _, _, _, masked, _⟩
  · rw [empty] at active
    cases active
  · exact masked

theorem protected_shape_unmasked {state} (good : ProtectedShape state) (unmasked : state.masked = false) :
    state.working = [] ∧ InterruptibleFrames state.frames := by
  rcases good with ⟨_, empty, frames⟩ | ⟨_, _, _, _, masked, _⟩
  · exact ⟨empty, frames⟩
  · rw [unmasked] at masked
    cases masked

theorem return_preserves_interruptible_state {config state frame rest remaining}
    (frames : state.frames = frame :: rest) (masked : state.masked = false) (empty : state.working = [])
    (safe : InterruptibleFrames state.frames) :
    ProtectedShape (executeOperation config state frame rest .returnToCaller remaining).2 := by
  have unchanged : ProtectedShape state := Or.inl ⟨masked, empty, safe⟩
  have frameSafe : InterruptibleCode frame.code ∧ InterruptibleFrames rest := by
    simpa [frames, InterruptibleFrames] using safe
  have restSafe := frameSafe.2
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
        · apply Or.inl
          simpa [executeOperation, saved, same] using And.intro masked (And.intro empty restSafe)
        · simpa [executeOperation, saved, same] using unchanged

theorem operation_preserves_protected_shape {config state frame rest operation remaining}
    (frames : state.frames = frame :: rest) (code : frame.code = operation :: remaining)
    (good : ProtectedShape state) :
    ProtectedShape (executeOperation config state frame rest operation remaining).2 := by
  rcases good with ⟨masked, empty, safe⟩ | ⟨current, older, currentFrames, olderSafe, masked, phase⟩
  · have frameSafe : InterruptibleCode frame.code ∧ InterruptibleFrames rest := by
      simpa [frames, InterruptibleFrames] using safe
    rcases frameSafe.1 with noCode | localCode | maskCode | returnCode | observeCode
    · rw [code] at noCode
      cases noCode
    · have same : operation = .localAction ∧ remaining = [.mask, .beginShared .primary, .finishShared .primary, .unmask, .returnToCaller] := by
        simpa [safeFirstCode] using List.cons.inj (code.symm.trans localCode)
      rcases same with ⟨rfl, rfl⟩
      exact Or.inl ⟨masked, empty, ⟨Or.inr (Or.inr (Or.inl rfl)), frameSafe.2⟩⟩
    · have same : operation = .mask ∧ remaining = beforeCriticalCode := List.cons.inj (code.symm.trans maskCode)
      rcases same with ⟨rfl, rfl⟩
      exact Or.inr ⟨_, rest, rfl, frameSafe.2, rfl, Or.inl ⟨rfl, empty⟩⟩
    · have same : operation = .returnToCaller ∧ remaining = [] := List.cons.inj (code.symm.trans returnCode)
      rcases same with ⟨rfl, rfl⟩
      exact return_preserves_interruptible_state frames masked empty safe
    · have same : operation = .observe .primary ∧ remaining = [.returnToCaller] := List.cons.inj (code.symm.trans observeCode)
      rcases same with ⟨rfl, rfl⟩
      have notBusy : busy state .primary = false := by simp [busy, empty]
      simp only [executeOperation, notBusy, Bool.false_eq_true, and_false, ↓reduceIte]
      exact Or.inl ⟨masked, empty, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), frameSafe.2⟩⟩
  · have identical : current = frame ∧ older = rest := List.cons.inj (currentFrames.symm.trans frames)
    rcases identical with ⟨sameFrame, sameRest⟩
    subst current
    subst older
    rcases phase with ⟨beforeCode, empty⟩ | ⟨duringCode, owned⟩ | ⟨afterCode, empty⟩
    · have same : operation = .beginShared .primary ∧ remaining = duringCriticalCode := List.cons.inj (code.symm.trans beforeCode)
      rcases same with ⟨rfl, rfl⟩
      have notBusy : busy state .primary = false := by simp [busy, empty]
      simp only [executeOperation, notBusy, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨_, rest, rfl, olderSafe, masked, Or.inr (Or.inl ⟨rfl, by simp [empty]⟩)⟩
    · have same : operation = .finishShared .primary ∧ remaining = afterCriticalCode := List.cons.inj (code.symm.trans duringCode)
      rcases same with ⟨rfl, rfl⟩
      have belongs : (⟨.frame frame.activation, .primary⟩ : Work) ∈ state.working := by simp [owned]
      simp only [executeOperation, belongs, ↓reduceIte]
      exact Or.inr ⟨_, rest, rfl, olderSafe, masked, Or.inr (Or.inr ⟨rfl, by simp [owned]⟩)⟩
    · have same : operation = .unmask ∧ remaining = [.returnToCaller] := List.cons.inj (code.symm.trans afterCode)
      rcases same with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, empty, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), olderSafe⟩⟩

theorem active_step_preserves_protected_shape {state event} (good : ProtectedShape state) :
    ProtectedShape (activeStep protectedProgram state event) := by
  cases event with
  | unsupported opcode => exact good
  | deliver raw =>
    cases decoded : decodeSignal raw with
    | error reason => simpa [activeStep, decoded] using good
    | ok signal =>
      cases signal with
      | first =>
        by_cases masked : state.masked = true
        · simpa [activeStep, decoded, protectedProgram, Config.association, masked] using good
        · have unmasked : state.masked = false := by cases value : state.masked <;> simp_all
          have idle := protected_shape_unmasked good unmasked
          cases frames : state.frames with
          | nil => simpa [activeStep, decoded, protectedProgram, Config.association, masked, frames] using good
          | cons caller rest =>
            have afterGood : ProtectedShape { state with
                frames := ⟨state.nextInvocation, .handler .first .first, safeFirstCode,
                  some (.frame caller.activation)⟩ :: state.frames } :=
              Or.inl ⟨unmasked, idle.1, ⟨Or.inr (Or.inl rfl), idle.2⟩⟩
            simpa [activeStep, decoded, protectedProgram, Config.association, Config.entryPolicy,
              Config.code, unmasked, frames, record, ProtectedShape] using afterGood
      | second =>
        by_cases masked : state.masked = true
        · simpa [activeStep, decoded, protectedProgram, Config.association, masked] using good
        · have unmasked : state.masked = false := by cases value : state.masked <;> simp_all
          have idle := protected_shape_unmasked good unmasked
          cases frames : state.frames with
          | nil => simpa [activeStep, decoded, protectedProgram, Config.association, masked, frames] using good
          | cons caller rest =>
            have afterGood : ProtectedShape { state with
                frames := ⟨state.nextInvocation, .handler .second .second, safeSecondCode,
                  some (.frame caller.activation)⟩ :: state.frames } :=
              Or.inl ⟨unmasked, idle.1, ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), idle.2⟩⟩
            simpa [activeStep, decoded, protectedProgram, Config.association, Config.entryPolicy,
              Config.code, unmasked, frames, record, ProtectedShape] using afterGood
  | run activation =>
    cases frames : state.frames with
    | nil => simpa [activeStep, frames] using good
    | cons frame rest =>
      by_cases wrong : frame.activation ≠ activation
      · simpa [activeStep, frames, wrong] using good
      · cases code : frame.code with
        | nil => simpa [activeStep, frames, wrong, code] using good
        | cons operation remaining =>
          have next := operation_preserves_protected_shape (config := protectedProgram) frames code good
          simpa [activeStep, frames, wrong, code, record] using next

theorem step_preserves_protected_shape {state event} (good : ProtectedShape state) :
    ProtectedShape (step protectedProgram state event) := by
  cases failed : state.failure with
  | some reason => simpa [step, failed] using good
  | none => simpa [step, failed] using active_step_preserves_protected_shape good

theorem protected_program_all_runs {events final}
    (run : TransitionSystem.Runs (Step protectedProgram) (initial protectedProgram) events final) :
    ProtectedShape final := by
  apply TransitionSystem.invariant (safe := ProtectedShape) ?_ (by exact Or.inl ⟨rfl, rfl, ⟨Or.inl rfl, trivial⟩⟩) run
  intro before event after moved safe
  change after = step protectedProgram before event at moved
  rw [moved]
  exact step_preserves_protected_shape safe

theorem masked_delivery_cannot_enter {config before event after handler signal invocation interrupted}
    (masked : before.masked = true) (move : Step config before event after) :
    ¬ (execution config).delivers before event after handler signal invocation interrupted := by
  rintro ⟨called, associated, _, _, entries⟩
  subst event
  change after = step config before _ at move
  have unchanged : after.entries = before.entries := by
    rw [move]
    cases failed : before.failure with
    | some reason => simp [step, failed]
    | none =>
      cases signal <;> simp [step, failed, activeStep, decodeSignal, signalId, associated, masked, record]
  have lengths := congrArg List.length (unchanged.symm.trans entries)
  simp at lengths

theorem protected_program_excludes_432 :
    ¬ DangerousSignalHandlerNotDisabled (execution protectedProgram) (interpretation protectedProgram) (initial protectedProgram) := by
  rintro ⟨events, before, originalDelivery, started, between, active, incomingDelivery, after,
    original, incoming, originalSignal, incomingSignal, originalInvocation, incomingInvocation,
    originalInterrupted, incomingInterrupted, resource, scope,
    run, entered, _, _, _, later, _, _, _, required, _, _, _, moved, arrived, _⟩
  have preserves : ∀ before event after, Step protectedProgram before event after →
      ProtectedShape before → ProtectedShape after := by
    intro before event after transition safe
    change after = step protectedProgram before event at transition
    rw [transition]
    exact step_preserves_protected_shape safe
  have earlier := protected_program_all_runs run
  have begun := preserves before originalDelivery started entered earlier
  have good := TransitionSystem.invariant preserves begun later
  cases resource with
  | flag flag => exact required.2
  | data cell =>
    have masked := protected_shape_work_is_masked good required.2.1
    exact masked_delivery_cannot_enter masked moved arrived

theorem local_program_excludes_432 {config}
    (regularLocal : LocalCode config.regularCode)
    (handlersLocal : ∀ handler, LocalCode (config.code handler)) :
    ¬ DangerousSignalHandlerNotDisabled (execution config) (interpretation config) (initial config) := by
  rintro ⟨events, before, originalDelivery, started, between, active, _, _, _, incoming,
    _, _, originalInvocation, _, _, _, resource, _,
    run, entered, _, _, _, later, _, _, _, required, _⟩
  have start : LocalState (initial config) := ⟨⟨regularLocal, trivial⟩, rfl⟩
  have preserves : ∀ before event after, Step config before event after → LocalState before → LocalState after := by
    intro before event after moved safe
    change after = step config before event at moved
    rw [moved]
    exact step_preserves_local_state handlersLocal safe
  have earlier := TransitionSystem.invariant preserves start run
  have begun := preserves before originalDelivery started entered earlier
  have good := TransitionSystem.invariant preserves begun later
  cases resource with
  | flag resource => exact required.2
  | data cell =>
    have activeWork := required.2.1
    rw [good.2] at activeWork
    cases activeWork

theorem absent_registrations_excludes_432 {config}
    (absent : ∀ signal, config.association signal = none) :
    ¬ DangerousSignalHandlerNotDisabled (execution config) (interpretation config) (initial config) := by
  rintro ⟨_, before, event, after, _, _, _, _, original, _, signal, _, invocation, _, interrupted, _, _, _,
    _, _, _, _, arrived, _⟩
  have associated := arrived.2.1
  rw [absent signal] at associated
  cases associated

end CWE.SensitiveSignalRuntime
