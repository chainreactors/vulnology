import Vulnology.Mod.ReentrantCallRuntime

namespace CWE.ReentrantCallExamples

open ReentrantCallRuntime ReentrantCallInterpretation

abbrev unchecked : Program := ⟨false,.direct,true,true,false⟩
abbrev guarded : Program := {unchecked with guarded := true}
abbrev recursive : Program := {unchecked with route := .sameFunction}
abbrev deep : Program := {unchecked with route := .deep}
abbrev restoring : Program := {unchecked with restoreAfter := true}
abbrev localProgram : Program := {unchecked with route := .localOnly}
abbrev safe : Program := {localProgram with guarded := true}
abbrev serialProgram : Program := {unchecked with route := .noCall}
def priorTrace : List (Nat × Event × Status) :=
  [(0,.unsupported 90,.error .unsupportedPrimitive),(1,.tick none,.error .unknownFrame)]
abbrev start : Machine := initial .primary priorTrace
def ticks (ids : List Nat) : List Event := ids.map fun id => .tick (some id)
def state (program : Program) (consumed : List Nat) : Machine := execute program (ticks consumed) start
def move (program : Program) (consumed : List Nat) (next : Nat) : TransitionSystem.History.Move Machine Event :=
  ⟨state program consumed,.tick (some next),step program (state program consumed) (.tick (some next))⟩
abbrev caller : Invocation := ⟨0,none,0,.driver,.primary,0⟩
abbrev original : Invocation := ⟨2,some 0,0,.sensitive,.primary,1⟩
abbrev entry : Invocation := ⟨3,some 2,0,.callback,.primary,2⟩
abbrev replacement : Invocation := ⟨4,some 3,0,.replacement,.primary,3⟩
abbrev recursiveFrame : Invocation := ⟨4,some 3,0,.sensitive,.primary,3⟩
abbrev bridge : Invocation := ⟨4,some 3,0,.bridge,.primary,3⟩
abbrev deepReplacement : Invocation := ⟨5,some 4,0,.replacement,.primary,4⟩

theorem guarded_excludes_both (initial : Machine) :
    ¬ ConcurrentNonReentrantCall (concurrent guarded) initial ∧
    ¬ UnintendedNestedNonReentrantInvocation (nested guarded) initial :=
  ⟨guarded_excludes_concurrent guarded initial rfl,guarded_excludes_nested guarded initial rfl⟩

theorem belief_is_independent :
    ¬ UnintendedNestedNonReentrantInvocation (nested {unchecked with believesReentrant := false}) start :=
  absent_belief_excludes_nested _ _ rfl

theorem preservation_contract_is_independent :
    ¬ UnintendedNestedNonReentrantInvocation (nested {unchecked with assumesUnchanged := false}) start :=
  absent_assumption_excludes_nested _ _ rfl


theorem unguarded_drivers_overlap (program : Program) (unguarded : program.guarded = false) :
    ConcurrentNonReentrantCall (concurrent program) start := by
  obtain ⟨guard, route, belief, assumption, restore⟩ := program
  change guard = false at unguarded
  subst guard
  let p : Program := ⟨false, route, belief, assumption, restore⟩
  refine ⟨history p (ticks [0,1]) start,(ticks [0,1]).foldl (step p) start,
    0,1,move p [] 0,move p [0] 1,caller,original,⟨1,none,1,.driver,.primary,0⟩,.sensitive,.primary,
    TransitionSystem.History.record_valid _ _ _,rfl,rfl,by decide,?_,rfl,?_,?_,Or.inl ?_⟩
  · change invokes unchecked start (.tick (some 0)) (state unchecked [0]) caller original .sensitive .primary
    decide
  · change active (state unchecked [0]) original
    decide
  · change (concurrent unchecked).competing (state unchecked [0]) original ⟨1,none,1,.driver,.primary,0⟩
    simp only [concurrent]
    decide
  · refine ⟨⟨3,some 1,1,.sensitive,.primary,1⟩, ?_⟩
    change invokes unchecked (state unchecked [0]) (.tick (some 1)) (state unchecked [0,1]) _ _ _ _
    decide

theorem concurrent_same_function_needs_no_damage : ConcurrentNonReentrantCall (concurrent unchecked) start :=
  unguarded_drivers_overlap unchecked rfl


theorem same_context_nested_opportunity : ConcurrentNonReentrantCall (concurrent recursive) start := by
  refine ⟨history recursive (ticks [0,2,2,3]) start,(ticks [0,2,2,3]).foldl (step recursive) start,
    0,3,move recursive [] 0,move recursive [0,2,2] 3,caller,original,entry,.sensitive,.primary,
    TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals try decide
  left
  exact ⟨recursiveFrame,by decide⟩


theorem different_function_influences_sensitive_state : ConcurrentNonReentrantCall (concurrent unchecked) start := by
  refine ⟨history unchecked (ticks [0,2,2,3]) start,(ticks [0,2,2,3]).foldl (step unchecked) start,
    0,3,move unchecked [] 0,move unchecked [0,2,2] 3,caller,original,entry,.sensitive,.primary,
    TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals try decide
  right
  decide


theorem different_method_entry_effect_is_nested : UnintendedNestedNonReentrantInvocation (nested unchecked) start := by
  refine ⟨history unchecked (ticks [0,2,2,3]) start,(ticks [0,2,2,3]).foldl (step unchecked) start,
    2,3,3,move unchecked [0,2] 2,move unchecked [0,2,2] 3,
    move unchecked [0,2,2] 3,original,entry,entry,replacement,replacement,
    .callback,.replacement,.primary,.primary,TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals decide


theorem deep_actual_call_path : UnintendedNestedNonReentrantInvocation (nested deep) start := by
  refine ⟨history deep (ticks [0,2,2,3,4]) start,(ticks [0,2,2,3,4]).foldl (step deep) start,
    2,4,4,move deep [0,2] 2,move deep [0,2,2,3] 4,
    move deep [0,2,2,3] 4,original,entry,bridge,deepReplacement,deepReplacement,
    .callback,.replacement,.primary,.primary,TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals decide


theorem same_function_nested_effect : UnintendedNestedNonReentrantInvocation (nested recursive) start := by
  refine ⟨history recursive (ticks [0,2,2,3,4,4,5,4]) start,(ticks [0,2,2,3,4,4,5,4]).foldl (step recursive) start,
    2,3,7,move recursive [0,2] 2,move recursive [0,2,2] 3,
    move recursive [0,2,2,3,4,4,5] 4,original,entry,entry,recursiveFrame,recursiveFrame,
    .callback,.sensitive,.primary,.primary,TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals decide


theorem restoration_does_not_erase_prior_violation : UnintendedNestedNonReentrantInvocation (nested restoring) start := by
  refine ⟨history restoring (ticks [0,2,2,3,4]) start,(ticks [0,2,2,3,4]).foldl (step restoring) start,
    2,3,3,move restoring [0,2] 2,move restoring [0,2,2] 3,
    move restoring [0,2,2] 3,original,entry,entry,replacement,replacement,
    .callback,.replacement,.primary,.primary,TransitionSystem.History.record_valid _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (simp only [nested, concurrent])
  all_goals decide


theorem opportunity_before_any_cell_change : (state unchecked [0,1]).cells = start.cells := rfl

theorem restored_final_cells : (state restoring [0,2,2,3,4]).cells = start.cells := rfl

theorem own_write_is_not_competition :
    ordinaryWrite unchecked (state unchecked [0,2,2,3,4,4,3]) (.tick (some 2))
      (state unchecked [0,2,2,3,4,4,3,2]) original .primary ∧
    ¬ (concurrent unchecked).competing (state unchecked [0,2,2,3,4,4,3]) original original := by
  try (simp only [nested, concurrent])
  decide

theorem same_function_disjoint_state :
    let independent := initial .secondary priorTrace
    let before := execute unchecked (ticks [0]) independent
    let after := execute unchecked (ticks [0,1]) independent
    invokes unchecked before (.tick (some 1)) after ⟨1,none,1,.driver,.secondary,0⟩
      ⟨3,some 1,1,.sensitive,.secondary,1⟩ .sensitive .secondary ∧
    ¬ (concurrent unchecked).competing before original ⟨1,none,1,.driver,.secondary,0⟩ := by
  try (simp only [nested, concurrent])
  decide

theorem reentrant_local_body_is_real :
    nonReentrant .localCode = false ∧
    (state localProgram [0,2,2,3,4]).cells = start.cells ∧
    (lookup (state localProgram [0,2,2,3,4]) 4).map Activation.localValue = some 1 := by
  try (simp only [nested, concurrent])
  decide

theorem serial_return_is_not_active_overlap :
    ¬ active (state serialProgram [0,2,2,3,2,2,0]) original ∧
    invokes serialProgram (state serialProgram [0,2,2,3,2,2,0]) (.tick (some 1))
      (state serialProgram [0,2,2,3,2,2,0,1]) ⟨1,none,1,.driver,.primary,0⟩
      ⟨4,some 1,1,.sensitive,.primary,1⟩ .sensitive .primary := by
  try (simp only [nested, concurrent])
  decide

theorem unrelated_root_write_has_no_nested_ancestry :
    let result := state unchecked [0,2,2,1,4,4,5]
    result.cells.primary = 7 ∧
    ¬ within result entry ⟨6,some 5,1,.replacement,.primary,3⟩ := by
  try (simp only [nested, concurrent])
  decide

theorem archived_returned_frame_is_not_active :
    known (state serialProgram [0,2,2,3]) entry ∧
    ¬ active (state serialProgram [0,2,2,3]) entry := by
  try (simp only [nested, concurrent])
  decide

theorem guarded_allows_real_success :
    let program := {localProgram with guarded := true}
    let result := perform program (ticks [0,2,2,3,4,4,3,2,2,0]) start
    result.error = none ∧ result.remaining = [] ∧ result.state.cells.primary = 1 ∧
    (lookup result.state 4).map Activation.localValue = some 1 := by
  try (simp only [nested, concurrent])
  decide

theorem guarded_rejection_retains_shared_snapshot :
    let before := {start with cells := ⟨5,0⟩}
    let events := ticks [0,2,2,3,4]
    let consumed := execute guarded (ticks [0,2,2]) before
    perform guarded events before =
      ⟨record consumed consumed (.tick (some 3)) (.error .protectedState),some .protectedState,[.tick (some 4)]⟩ ∧
    (perform guarded events before).state.scratch.primary = 5 := by
  try (simp only [nested, concurrent])
  decide

theorem unknown_frame_is_explicit :
    perform unchecked [.tick none,.tick (some 0)] start =
      ⟨record start start (.tick none) (.error .unknownFrame),some .unknownFrame,[.tick (some 0)]⟩ := rfl

theorem missing_frame_is_explicit :
    perform unchecked [.tick (some 99),.tick (some 0)] start =
      ⟨record start start (.tick (some 99)) (.error .unknownFrame),some .unknownFrame,[.tick (some 0)]⟩ := rfl

theorem wrong_frame_preserves_prefix :
    let consumed := state unchecked [0]
    perform unchecked (ticks [0,0,1]) start =
      ⟨record consumed consumed (.tick (some 0)) (.error .wrongFrame),some .wrongFrame,[.tick (some 1)]⟩ := rfl

theorem unknown_function_does_not_execute_reference :
    let program := {unchecked with route := .unknownFunction}
    let consumed := state program [0,2,2]
    perform program (ticks [0,2,2,3,1]) start =
      ⟨record consumed consumed (.tick (some 3)) (.error .unknownFunction),some .unknownFunction,[.tick (some 1)]⟩ := rfl

theorem unknown_resource_does_not_execute_reference :
    let program := {unchecked with route := .unknownResource}
    let consumed := state program [0,2,2]
    perform program (ticks [0,2,2,3,1]) start =
      ⟨record consumed consumed (.tick (some 3)) (.error .unknownResource),some .unknownResource,[.tick (some 1)]⟩ := rfl

theorem late_error_retains_actual_write_and_history :
    let consumed := state unchecked [0,2,2,3]
    let result := perform unchecked (ticks [0,2,2,3] ++ [.unsupported 91,.tick (some 1)]) start
    result = ⟨record consumed consumed (.unsupported 91) (.error .unsupportedPrimitive),
      some .unsupportedPrimitive,[.tick (some 1)]⟩ ∧ result.state.cells.primary = 7 := by
  try (simp only [nested, concurrent])
  decide

theorem inactive_frame_is_explicit :
    let consumed := state serialProgram [0,2,2,3,2,2,0]
    perform serialProgram (ticks [0,2,2,3,2,2,0,0,1]) start =
      ⟨record consumed consumed (.tick (some 0)) (.error .inactiveFrame),some .inactiveFrame,[.tick (some 1)]⟩ := rfl

theorem duplicate_frame_is_rejected :
    let before := {start with nextId := 0}
    perform unchecked (ticks [0,1]) before =
      ⟨record before before (.tick (some 0)) (.error .duplicateFrame),some .duplicateFrame,[.tick (some 1)]⟩ := rfl

theorem invalid_pc_is_explicit :
    let before := modify start 0 fun frame => {frame with pc := 99}
    perform unchecked (ticks [0,1]) before =
      ⟨record before before (.tick (some 0)) (.error .pastEnd),some .pastEnd,[.tick (some 1)]⟩ := rfl

theorem existing_first_error_and_suffix_are_exact (events : List Event) :
    let before := {start with failure := some .unknownResource}
    perform unchecked events before = ⟨before,some .unknownResource,events⟩ := by
  cases events <;> rfl

end CWE.ReentrantCallExamples
