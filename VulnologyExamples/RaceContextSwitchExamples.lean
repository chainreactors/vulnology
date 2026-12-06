import Vulnology.Mod.RaceContextSwitchRuntime

namespace CWE.ContextSwitchExamples

open ContextSwitchRuntime

theorem trusted_to_untrusted_window :
    ContextSwitchRace (interpretation .exposed) (initial .trusted) := by
  let beginEvent := Event.beginSwitch 80 .untrusted
  let started := step .exposed (initial .trusted) beginEvent
  refine ⟨[], initial .trusted, beginEvent, started, [], started,
    .request 80 .untrusted, step .exposed started (.request 80 .untrusted), 80, .trusted, .untrusted,
    .nil _, rfl, trivial, ?_, ?_, ?_, .nil _, ?_, rfl, ?_⟩
  all_goals decide

theorem untrusted_to_trusted_window :
    ContextSwitchRace (interpretation .exposed) (initial .untrusted) := by
  let beginEvent := Event.beginSwitch 81 .trusted
  let started := step .exposed (initial .untrusted) beginEvent
  refine ⟨[], initial .untrusted, beginEvent, started, [], started,
    .request 81 .trusted, step .exposed started (.request 81 .trusted), 81, .untrusted, .trusted,
    .nil _, rfl, trivial, ?_, ?_, ?_, .nil _, ?_, rfl, ?_⟩
  all_goals decide

theorem window_does_not_require_completed_action :
    (execute .exposed [.beginSwitch 80 .untrusted] (initial .trusted)).proposals = [] ∧
    (execute .exposed [.beginSwitch 80 .untrusted] (initial .trusted)).authority = .trusted ∧
    ContextSwitchRace (interpretation .exposed) (initial .trusted) :=
  ⟨rfl, rfl, trusted_to_untrusted_window⟩

theorem same_security_class_is_not_an_attacker_effect :
    securityClass .untrusted = securityClass .peer ∧
    ¬ (interpretation .exposed).attackerEffect
      (execute .exposed [.beginSwitch 82 .peer] (initial .untrusted)) (.request 82 .peer)
      (execute .exposed [.beginSwitch 82 .peer, .request 82 .peer] (initial .untrusted))
      82 .untrusted .peer := ⟨rfl, by decide⟩

theorem atomic_program_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .atomic) state := atomic_all_schedules_safe state

theorem bound_program_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .bound) state := bound_all_schedules_safe state

theorem inaccessible_program_safe (state : Machine) :
    ¬ ContextSwitchRace (interpretation .inaccessible) state := inaccessible_all_schedules_safe state

theorem bound_request_uses_its_own_authority :
    (execute .bound [.beginSwitch 80 .untrusted, .request 80 .untrusted] (initial .trusted)).proposals =
      [⟨80, .untrusted, .untrusted⟩] := rfl

theorem wrong_switch_retains_error_and_suffix :
    (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).error =
      some .occurrenceMismatch ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).remaining =
      [.finishSwitch 80] ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).state.proposals = [] :=
  ⟨rfl, rfl, rfl⟩

theorem wrong_context_does_not_stage :
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .trusted] (initial .trusted)).error = some .contextMismatch ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .trusted] (initial .trusted)).state.proposals = [] := ⟨rfl, rfl⟩

theorem occurrence_cannot_be_reused :
    (perform .exposed [.beginSwitch 80 .untrusted, .finishSwitch 80, .beginSwitch 80 .trusted] (initial .trusted)).error =
      some .duplicateOccurrence ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .finishSwitch 80, .beginSwitch 80 .trusted] (initial .trusted)).state.begun =
      [80] := ⟨rfl, rfl⟩

theorem late_error_retains_pending_behavior :
    perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted) =
      ⟨execute .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9] (initial .trusted),
        some .unsupportedPrimitive, [.finishSwitch 80]⟩ ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted)).state.proposals =
      [⟨80, .untrusted, .trusted⟩] ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted)).state.trace.length = 3 :=
  ⟨rfl, rfl, rfl⟩

theorem all_prior_history_preserved (mode state event) :
    ∃ suffix, (step mode state event).trace = state.trace ++ suffix := step_preserves_history mode state event

end CWE.ContextSwitchExamples
