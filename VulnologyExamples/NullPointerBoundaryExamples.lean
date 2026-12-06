import Vulnology.CWE.UncheckedNullExecution
import VulnologyExamples.NullPointerExamples

namespace CWE.NullPointerExamples

open NullPointerProtocol

abbrev validEnvironment : NullPointerProtocol.Environment :=
  { environment with resolver := some [⟨7, pointer⟩] }
abbrev allocatedState : NullPointerProtocol.State := (allocate validEnvironment initial allocation).1
abbrev validCall : Call := ⟨1, .lookup 7, some (.pointer pointer), .success⟩
abbrev validProducedState : NullPointerProtocol.State := (produce validEnvironment allocatedState (.lookup 7)).1
abbrev validCheckedState : NullPointerProtocol.State := (check .correct validProducedState 1).1
abbrev validRequest : Request := ⟨.returned 1, .scalar⟩
abbrev validCoreRead : TypedResourceProtocol.AccessExecution := ⟨1,
  ⟨1, 100, .scalar, 1, [42], 0, .allocation, true⟩, ⟨pointer, .scalar⟩, .value 42⟩
abbrev validRead : NullPointerProtocol.Read := ⟨3, validRequest, .pointer pointer, some 1, .value 42, some validCoreRead⟩

def validContext : ReadContext checked validEnvironment where
  trace := [.allocate allocation, .produce (.lookup 7), .check 1]
  before := validCheckedState
  reachable := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  request := validRequest
  execution := validRead
  actual := rfl
  sameRequest := rfl

theorem checked_caller_has_real_nonnull_read_value :
    (run checked validEnvironment allocatedState (.lookup 7) .scalar).2 = .read validRead := rfl
theorem nonnull_read_reuses_real_core_access :
    validRead.core = some validCoreRead ∧ validCoreRead.outcome = .value 42 := ⟨rfl, rfl⟩
theorem checked_actual_read_excludes_null_dereference :
    ¬ NullPointerDereference validContext.model validRead :=
  checked_context_excludes_nullPointerDereference validContext rfl validRead
theorem checked_actual_read_excludes_every_null_return_chain (call : Call) :
    ¬ UncheckedNullReturnDereference validContext.chainModel call validRead := by
  intro chain
  exact checked_actual_read_excludes_null_dereference
    (uncheckedNullChain_results_in_same_nullDereference chain)

abbrev uncheckedValidRead : NullPointerProtocol.Read :=
  ⟨2, validRequest, .pointer pointer, some 1, .value 42, some validCoreRead⟩

def uncheckedValidContext : ReadContext unchecked validEnvironment where
  trace := [.allocate allocation, .produce (.lookup 7)]
  before := validProducedState
  reachable := .cons rfl (.cons rfl (.nil _))
  request := validRequest
  execution := uncheckedValidRead
  actual := rfl
  sameRequest := rfl

theorem unchecked_success_is_return_defect_without_null_chain :
    UncheckedReturnValue uncheckedValidContext.returnChecks validCall ∧
    ¬ UncheckedNullReturnDereference uncheckedValidContext.chainModel validCall uncheckedValidRead := by
  refine ⟨⟨List.mem_cons_self, .pointer pointer, rfl, trivial, rfl⟩, ?_⟩
  intro chain
  have impossible : CallStatus.success = .failure := chain.2.2.2.1
  cases impossible

abbrev noReturnCall : Call := ⟨0, .noReturn, none, .thrown⟩
abbrev noReturnState : NullPointerProtocol.State := (produce environment initial .noReturn).1
abbrev afterNoReturnRead : NullPointerProtocol.Read := ⟨1, literalRequest, .null, none, .nullFault, none⟩

def noReturnContext : ReadContext unchecked environment where
  trace := [.produce .noReturn]
  before := noReturnState
  reachable := .cons rfl (.nil _)
  request := literalRequest
  execution := afterNoReturnRead
  actual := rfl
  sameRequest := rfl

theorem no_completed_return_is_not_a_null_return :
    noReturnCall.value = none ∧
    (uncheckedRead environment noReturnState failedRequest).2 = .refused .noReturnedValue := ⟨rfl, rfl⟩
theorem no_completed_return_is_not_unchecked_return :
    ¬ UncheckedReturnValue noReturnContext.returnChecks noReturnCall := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible
theorem no_completed_return_cannot_form_chain_to_unrelated_null_read :
    ¬ UncheckedNullReturnDereference noReturnContext.chainModel noReturnCall afterNoReturnRead :=
  fun chain => no_completed_return_is_not_unchecked_return
    (uncheckedNullChain_starts_with_same_uncheckedReturn chain)
theorem throwing_caller_stops_without_dereferencing :
    (run unchecked environment initial .noReturn .scalar).2 = .stopped .producerException ∧
    (run unchecked environment initial .noReturn .scalar).1.reads = [] := ⟨rfl, rfl⟩

abbrev undefinedEnvironment : NullPointerProtocol.Environment :=
  { environment with nullBehavior := some .undefined }
abbrev undefinedRead : NullPointerProtocol.Read := ⟨1, failedRequest, .null, some 0, .undefined, none⟩

def undefinedContext : ReadContext unchecked undefinedEnvironment where
  trace := [.produce (.lookup 9)]
  before := failedState
  reachable := .cons rfl (.nil _)
  request := failedRequest
  execution := undefinedRead
  actual := rfl
  sameRequest := rfl

theorem known_undefined_still_has_actual_null_dereference :
    NullPointerDereference undefinedContext.model undefinedRead :=
  ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩
theorem known_undefined_still_has_the_actual_return_chain :
    UncheckedNullReturnDereference undefinedContext.chainModel failedCall undefinedRead :=
  ⟨List.mem_cons_self, List.mem_cons_self, trivial, rfl, .null, 0, 1,
    rfl, trivial, rfl, rfl, rfl, ⟨rfl, rfl⟩, trivial, rfl,
    ⟨List.mem_cons_self, rfl⟩, ⟨rfl, rfl⟩, (by change (0 : Nat) < 1; decide), ⟨rfl, rfl, rfl, rfl⟩⟩
theorem undefined_does_not_preserve_a_known_post_heap :
    (uncheckedRead undefinedEnvironment failedState failedRequest).1.heap = none := rfl
theorem old_snapshot_cannot_be_used_after_undefined :
    (uncheckedRead undefinedEnvironment (uncheckedRead undefinedEnvironment failedState failedRequest).1 literalRequest).2 =
      .refused .unknownHeap := rfl
theorem allocation_cannot_recover_a_default_heap_after_undefined :
    (allocate undefinedEnvironment (uncheckedRead undefinedEnvironment failedState failedRequest).1 allocation).2 =
      .refused .unknownHeap := rfl

theorem missing_pointer_observation_is_not_null (history) :
    observePointer none history = (.error .unknownPointer, history ++ [.unknownPointer]) := rfl
theorem explicit_null_is_a_known_pointer_value (history) :
    observePointer (some .null) history = (.ok .null, history) := rfl
theorem missing_outcome_is_not_fault_or_undefined (history) :
    failedContext.observeOutcome none history = (.error .unknownOutcome, history ++ [.unknownOutcome]) := rfl
theorem actual_null_fault_is_known_observation (history) :
    failedContext.observeOutcome (some .nullFault) history = (.ok .nullFault, history) := rfl
theorem actual_undefined_is_known_observation (history) :
    undefinedContext.observeOutcome (some .undefined) history = (.ok .undefined, history) := rfl
theorem invented_word_is_inconsistent_observation (history) :
    failedContext.observeOutcome (some (.value 42)) history =
      (.error .inconsistentOutcome, history ++ [.inconsistentOutcome]) := rfl

theorem unknown_resolver_is_not_a_failed_null_return :
    (produce { environment with resolver := none } initial (.lookup 9)).2 = .refused .unknownResolver ∧
    (produce { environment with resolver := none } initial (.lookup 9)).1.calls = [] := ⟨rfl, rfl⟩
theorem known_empty_resolver_has_actual_failed_null_return :
    (produce environment initial (.lookup 9)).2 = .called failedCall := rfl
theorem unknown_null_behavior_is_not_an_actual_fault :
    (uncheckedRead { environment with nullBehavior := none } failedState failedRequest).2 =
      .refused .unknownNullBehavior ∧
    (uncheckedRead { environment with nullBehavior := none } failedState failedRequest).1.reads = [] := ⟨rfl, rfl⟩
theorem missing_operand_is_not_literal_null :
    (uncheckedRead environment initial ⟨.literal none, .scalar⟩).2 = .refused .unknownPointer := rfl
theorem invented_source_call_is_not_a_returned_null :
    (uncheckedRead environment failedState ⟨.returned 99, .scalar⟩).2 = .refused .unknownCall := rfl
theorem duplicate_check_does_not_overwrite_original_decision :
    (check .wrongFalse ignoredState 0).2 = .refused .duplicateCheck ∧
    (check .wrongFalse ignoredState 0).1.checks = ignoredState.checks := ⟨rfl, rfl⟩
theorem missing_configured_check_is_an_explicit_error :
    (unchecked.check failedState 0).2 = .refused .checkNotConfigured := rfl

abbrev releasedState : NullPointerProtocol.State := (release allocatedState pointer).1
abbrev reusedState : NullPointerProtocol.State := (allocate validEnvironment releasedState allocation).1

theorem nonnull_released_pointer_is_not_silently_null :
    (uncheckedRead validEnvironment releasedState ⟨.literal (some (.pointer pointer)), .scalar⟩).2 =
      .refused (.heap .released) := rfl
theorem address_reuse_does_not_repair_the_old_lifetime :
    (uncheckedRead validEnvironment reusedState ⟨.literal (some (.pointer pointer)), .scalar⟩).2 =
      .refused (.heap .staleLifetime) := rfl
theorem successful_release_reuses_actual_heap_effect :
    (release allocatedState pointer).2 = .released ∧
    (release allocatedState pointer).1.heap.map (fun heap => heap.resources.head?.map TypedResourceProtocol.Resource.live) =
      some (some false) := ⟨rfl, rfl⟩

theorem producer_error_preserves_complete_audit_prefix (history : List NullPointerProtocol.Audit) :
    (produce { environment with resolver := none } { initial with audit := history } (.lookup 9)).1.audit =
      history ++ [⟨history.length, none, .refused .unknownResolver⟩] := rfl
theorem read_guard_error_preserves_complete_audit_prefix (history : List NullPointerProtocol.Audit) :
    (read environment { failedState with audit := history } failedRequest).1.audit =
      history ++ [⟨history.length, some 0, .refused .nullGuard⟩] := rfl

end CWE.NullPointerExamples
