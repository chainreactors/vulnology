import Vulnology.Mod.SensitiveSignalRuntime

namespace CWE.SensitiveSignalExamples

open SignalRaceRuntime SensitiveSignalRuntime

abbrev withSensitivePrefix (suffix : List Operation) : Config :=
  ⟨90, some .first, some .second,
    .beginShared .primary :: suffix, [.observe .primary, .returnToCaller], [],
    .unrestricted, .unrestricted, none, none, .mustResume⟩
abbrev product : Config := withSensitivePrefix [.finishShared .primary, .returnToCaller]
abbrev firstEntered : Machine := step product (initial product) (.deliver 0)
abbrev firstBusy : Machine := step product firstEntered (.run 1)
abbrev incomingEntered : Machine := step product firstBusy (.deliver 1)

private theorem first_prefix_use (suffix : List Operation) :
    HandlerCanExecute (withSensitivePrefix suffix) .first (.beginShared .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 0]) (invocation := 1)
  all_goals exact of_decide_eq_true rfl

private theorem second_prefix_use (suffix : List Operation) :
    HandlerCanExecute (withSensitivePrefix suffix) .second (.observe .primary) := by
  apply body_capability_from_execution (schedule := [.deliver 1]) (invocation := 1)
  all_goals exact of_decide_eq_true rfl

private theorem shared_prefix_resource (suffix : List Operation) :
    (interpretation (withSensitivePrefix suffix)).sharedState .first .second (.data .primary) 90 :=
  ⟨rfl, capability_establishes_resource_use (first_prefix_use suffix) rfl,
    capability_establishes_resource_use (second_prefix_use suffix) rfl⟩

theorem entry_before_suffix (suffix : List Operation) :
    let config := withSensitivePrefix suffix
    DangerousSignalHandlerNotDisabled (execution config) (interpretation config) (initial config) := by
  let config := withSensitivePrefix suffix
  let entered := step config (initial config) (.deliver 0)
  let busy := step config entered (.run 1)
  let nested := step config busy (.deliver 1)
  refine ⟨[], initial config, .deliver 0, entered, [.run 1], busy, .deliver 1, nested,
    .first, .second, .first, .second, 1, 2, .frame 0, .frame 1, .data .primary, 90,
    .nil _, rfl, trivial, trivial, ?_, .cons rfl (.nil _), ?_, rfl,
    shared_prefix_resource suffix, ⟨rfl, ?_, Or.inl (second_prefix_use suffix)⟩,
    trivial, trivial, by decide, rfl, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, of_decide_eq_true rfl, List.Mem.head _, rfl, rfl⟩⟩
  all_goals exact of_decide_eq_true rfl

theorem first_body_really_uses_shared_data : HandlerCanExecute product .first (.beginShared .primary) :=
  first_prefix_use _

theorem second_body_really_uses_shared_data : HandlerCanExecute product .second (.observe .primary) :=
  second_prefix_use _

theorem shared_resource_is_same_actual_data :
    (interpretation product).sharedState .first .second (.data .primary) 90 :=
  shared_prefix_resource _

theorem unprevented_handler_entry_window :
    DangerousSignalHandlerNotDisabled (execution product) (interpretation product) (initial product) :=
  entry_before_suffix _

end CWE.SensitiveSignalExamples
