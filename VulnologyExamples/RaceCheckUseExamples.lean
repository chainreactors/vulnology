import Vulnology.Mod.RaceCheckUseRuntime

namespace CWE.CheckUseExamples

open CheckUseRuntime

abbrev initial : Machine := ⟨.first, .second, ⟨.user, 1⟩, ⟨.privileged, 0⟩, none, [], 0, [], none⟩
abbrev ownership : Ticket := ⟨0, .primary, .ownedByUser⟩
abbrev balanceTicket : Ticket := ⟨0, .primary, .positiveBalance⟩
abbrev pathCheck : Event := .check .primary .ownedByUser
abbrev numericCheck : Event := .check .primary .positiveBalance
abbrev replaceTarget : Event := .rebind .primary .second
abbrev takeBalance : Event := .balance .first 0

theorem target_replacement_is_toctou :
    TimeOfCheckUseRace (interpretation .unchecked) initial := by
  let checked := step .unchecked initial pathCheck
  let beforeUse := step .unchecked checked replaceTarget
  refine ⟨[], initial, pathCheck, checked, [replaceTarget], beforeUse,
    .use .primary, step .unchecked beforeUse (.use .primary), .primary, ownership,
    .nil _, rfl, trivial, ?_, ?_, .cons rfl (.nil _), ?_, rfl, ?_⟩
  all_goals decide

theorem numeric_invalidation_is_toctou :
    TimeOfCheckUseRace (interpretation .unchecked) initial := by
  let checked := step .unchecked initial numericCheck
  let beforeUse := step .unchecked checked takeBalance
  refine ⟨[], initial, numericCheck, checked, [takeBalance], beforeUse,
    .use .primary, step .unchecked beforeUse (.use .primary), .primary, balanceTicket,
    .nil _, rfl, trivial, ?_, ?_, .cons rfl (.nil _), ?_, rfl, ?_⟩
  all_goals decide

theorem checked_logical_designation_can_change_object :
    (step .unchecked initial pathCheck).resolve .primary = .first ∧
    (execute .unchecked [pathCheck, replaceTarget, .use .primary] initial).uses =
      [⟨.primary, .second, some ownership⟩] := ⟨rfl, rfl⟩

theorem changed_but_still_valid :
    conclusion (execute .unchecked [numericCheck, .balance .first 2] initial) .primary balanceTicket ∧
    (execute .unchecked [numericCheck, .balance .first 2, .use .primary] initial).failure = none := by
  exact ⟨by decide, rfl⟩

theorem unrelated_change_does_not_invalidate :
    conclusion (execute .unchecked [pathCheck, .owner .second .user] initial) .primary ownership ∧
    (execute .unchecked [pathCheck, .owner .second .user, .use .primary] initial).uses =
      [⟨.primary, .first, some ownership⟩] := ⟨by decide, rfl⟩

theorem rechecked_program_all_schedules_safe (state : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .rechecked) state := rechecked_all_schedules_safe state

theorem atomic_program_all_schedules_safe (state : Machine) :
    ¬ TimeOfCheckUseRace (interpretation .atomicOnly) state := atomic_all_schedules_safe state

theorem recheck_rejects_exact_stale_use :
    (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).error = some .staleCheck ∧
    (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).remaining = [.balance .first 9] ∧
    (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).state.uses = [] :=
  ⟨rfl, rfl, rfl⟩

theorem no_check_is_an_error :
    (perform .unchecked [.use .primary, pathCheck] initial).error = some .missingCheck ∧
    (perform .unchecked [.use .primary, pathCheck] initial).remaining = [pathCheck] ∧
    (perform .unchecked [.use .primary, pathCheck] initial).state.trace =
      [(0, .use .primary, .error .missingCheck)] := ⟨rfl, rfl, rfl⟩

theorem failed_check_halts_before_use :
    (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).error = some .checkRejected ∧
    (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).state.uses = [] ∧
    (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).remaining = [.use .secondary] :=
  ⟨rfl, rfl, rfl⟩

theorem unrelated_ticket_is_not_a_check :
    (perform .unchecked [pathCheck, .use .secondary] initial).error = some .ticketMismatch ∧
    (perform .unchecked [pathCheck, .use .secondary] initial).state.ticket = some ownership ∧
    (perform .unchecked [pathCheck, .use .secondary] initial).state.uses = [] := ⟨rfl, rfl, rfl⟩

theorem late_error_retains_effects_history_and_suffix :
    perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial =
      ⟨execute .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9] initial,
        some .unsupportedPrimitive, [.balance .first 9]⟩ ∧
    (perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial).state.uses =
      [⟨.primary, .second, some ownership⟩] ∧
    (perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial).state.trace.length = 4 :=
  ⟨rfl, rfl, rfl⟩

theorem all_prior_history_preserved (mode state event) :
    ∃ suffix, (step mode state event).trace = state.trace ++ suffix := step_preserves_history mode state event

end CWE.CheckUseExamples
