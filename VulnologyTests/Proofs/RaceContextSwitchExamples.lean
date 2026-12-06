import VulnologyExamples.RaceContextSwitchExamples

namespace VulnologyTests.Proofs.RaceContextSwitchExamples

theorem race_trusted_to_untrusted_window : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ContextSwitchRace (interpretation .exposed) (initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.trusted_to_untrusted_window

theorem race_untrusted_to_trusted_window : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ContextSwitchRace (interpretation .exposed) (initial .untrusted)
) :=
by exact CWE.ContextSwitchExamples.untrusted_to_trusted_window

theorem race_window_does_not_require_completed_action : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in (execute .exposed [.beginSwitch 80 .untrusted] (initial .trusted)).proposals = [] ∧
    (execute .exposed [.beginSwitch 80 .untrusted] (initial .trusted)).authority = .trusted ∧
    ContextSwitchRace (interpretation .exposed) (initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.window_does_not_require_completed_action

theorem race_same_security_class_is_not_an_attacker_effect : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in securityClass .untrusted = securityClass .peer ∧
    ¬ (interpretation .exposed).attackerEffect
      (execute .exposed [.beginSwitch 82 .peer] (initial .untrusted)) (.request 82 .peer)
      (execute .exposed [.beginSwitch 82 .peer, .request 82 .peer] (initial .untrusted))
      82 .untrusted .peer
) :=
by exact CWE.ContextSwitchExamples.same_security_class_is_not_an_attacker_effect

theorem race_bound_request_uses_its_own_authority : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in (execute .bound [.beginSwitch 80 .untrusted, .request 80 .untrusted] (initial .trusted)).proposals =
      [⟨80, .untrusted, .untrusted⟩]
) :=
by exact CWE.ContextSwitchExamples.bound_request_uses_its_own_authority

theorem race_wrong_switch_retains_error_and_suffix : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).error =
      some .occurrenceMismatch ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).remaining =
      [.finishSwitch 80] ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted, .finishSwitch 80] (initial .trusted)).state.proposals = []
) :=
by exact CWE.ContextSwitchExamples.wrong_switch_retains_error_and_suffix

theorem race_wrong_context_does_not_stage : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .trusted] (initial .trusted)).error = some .contextMismatch ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .trusted] (initial .trusted)).state.proposals = []
) :=
by exact CWE.ContextSwitchExamples.wrong_context_does_not_stage

theorem race_occurrence_cannot_be_reused : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in (perform .exposed [.beginSwitch 80 .untrusted, .finishSwitch 80, .beginSwitch 80 .trusted] (initial .trusted)).error =
      some .duplicateOccurrence ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .finishSwitch 80, .beginSwitch 80 .trusted] (initial .trusted)).state.begun =
      [80]
) :=
by exact CWE.ContextSwitchExamples.occurrence_cannot_be_reused

theorem race_late_error_retains_pending_behavior : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted) =
      ⟨execute .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9] (initial .trusted),
        some .unsupportedPrimitive, [.finishSwitch 80]⟩ ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted)).state.proposals =
      [⟨80, .untrusted, .trusted⟩] ∧
    (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9, .finishSwitch 80] (initial .trusted)).state.trace.length = 3
) :=
by exact CWE.ContextSwitchExamples.late_error_retains_pending_behavior

theorem race_atomic_program_safe : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ¬ ContextSwitchRace (interpretation .atomic) (ContextSwitchRuntime.initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.atomic_program_safe (CWE.ContextSwitchRuntime.initial .trusted)

theorem race_bound_program_safe : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ¬ ContextSwitchRace (interpretation .bound) (ContextSwitchRuntime.initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.bound_program_safe (CWE.ContextSwitchRuntime.initial .trusted)

theorem race_inaccessible_program_safe : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ¬ ContextSwitchRace (interpretation .inaccessible) (ContextSwitchRuntime.initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.inaccessible_program_safe (CWE.ContextSwitchRuntime.initial .trusted)

theorem race_context_all_prior_history : (
open CWE CWE.ContextSwitchRuntime CWE.ContextSwitchExamples in ∀ (mode : ContextSwitchRuntime.Mode) (state : ContextSwitchRuntime.Machine) (event : ContextSwitchRuntime.Event), ∃ suffix, (step mode state event).trace = state.trace ++ suffix
) :=
by intro mode state event; exact CWE.ContextSwitchExamples.all_prior_history_preserved mode state event

end VulnologyTests.Proofs.RaceContextSwitchExamples
