import Vulnology.CWE.UncheckedNull

namespace VulnologyTests.Proofs.UncheckedNull

theorem null_pointer_real_failed_return_reaches_actual_null_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.failedContext.model CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.real_failed_return_reaches_actual_null_dereference

theorem null_pointer_same_unchecked_failure_return_forms_complete_chain : (
CWE.UncheckedNullReturnDereference
  CWE.NullPointerExamples.failedContext.chainModel CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.same_unchecked_failure_return_forms_complete_chain

theorem null_pointer_chain_reuses_same_unchecked_return_witness : (
CWE.UncheckedReturnValue
  CWE.NullPointerExamples.failedContext.returnChecks CWE.NullPointerExamples.failedCall
) :=
CWE.NullPointerExamples.chain_reuses_same_unchecked_return_witness

theorem null_pointer_chain_has_same_actual_resultant_null_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.failedContext.model CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.chain_has_same_actual_resultant_null_dereference

theorem null_pointer_whole_unchecked_caller_really_dereferences_null : (
(CWE.NullPointerProtocol.run
      CWE.NullPointerProtocol.unchecked CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
      (CWE.NullPointerProtocol.Function.lookup 9) CWE.TypedResourceProtocol.Command.scalar).snd =
  CWE.NullPointerProtocol.Result.read CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.whole_unchecked_caller_really_dereferences_null

theorem null_pointer_checked_caller_performs_check_and_prevents_dereference : (
(CWE.NullPointerProtocol.run
        CWE.NullPointerProtocol.checked CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
        (CWE.NullPointerProtocol.Function.lookup 9) CWE.TypedResourceProtocol.Command.scalar).snd =
    CWE.NullPointerProtocol.Result.stopped CWE.NullPointerProtocol.Failure.exceptionalReturn ∧
  (CWE.NullPointerProtocol.run CWE.NullPointerProtocol.checked CWE.NullPointerExamples.environment
            CWE.NullPointerProtocol.initial (CWE.NullPointerProtocol.Function.lookup 9)
            CWE.TypedResourceProtocol.Command.scalar).fst.reads =
      [] ∧
    Option.map CWE.NullPointerProtocol.Check.exceptional
        (CWE.NullPointerProtocol.run CWE.NullPointerProtocol.checked CWE.NullPointerExamples.environment
                CWE.NullPointerProtocol.initial (CWE.NullPointerProtocol.Function.lookup 9)
                CWE.TypedResourceProtocol.Command.scalar).fst.checks.head? =
      Option.some Bool.true
) :=
CWE.NullPointerExamples.checked_caller_performs_check_and_prevents_dereference

theorem null_pointer_null_guard_refusal_is_not_an_actual_dereference : (
(CWE.NullPointerProtocol.read
        CWE.NullPointerExamples.environment CWE.NullPointerExamples.failedState
        CWE.NullPointerExamples.failedRequest).snd =
    CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.nullGuard ∧
  (CWE.NullPointerProtocol.read CWE.NullPointerExamples.environment CWE.NullPointerExamples.failedState
          CWE.NullPointerExamples.failedRequest).fst.reads =
    []
) :=
CWE.NullPointerExamples.null_guard_refusal_is_not_an_actual_dereference

theorem null_pointer_returning_inspecting_and_comparing_null_do_not_dereference : (
CWE.NullPointerExamples.failedCall.value =
    Option.some CWE.NullPointerProtocol.Nullable.null ∧
  (CWE.NullPointerProtocol.inspect CWE.NullPointerExamples.failedState
          (CWE.NullPointerProtocol.Operand.returned 0)).snd =
      CWE.NullPointerProtocol.Result.inspected CWE.NullPointerProtocol.Nullable.null ∧
    (CWE.NullPointerProtocol.inspect CWE.NullPointerExamples.failedState
              (CWE.NullPointerProtocol.Operand.returned 0)).fst.reads =
        [] ∧
      (CWE.NullPointerProtocol.check CWE.NullPointerProtocol.CheckMode.correct CWE.NullPointerExamples.failedState
              0).fst.reads =
        []
) :=
CWE.NullPointerExamples.returning_inspecting_and_comparing_null_do_not_dereference

theorem null_pointer_wrong_performed_check_still_reaches_null_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.wrongContext.model CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.wrong_performed_check_still_reaches_null_dereference

theorem null_pointer_wrong_check_reuses_incorrect_return_check_model : (
CWE.IncorrectReturnValueCheck
  CWE.NullPointerExamples.wrongContext.returnChecks CWE.NullPointerExamples.failedCall
) :=
CWE.NullPointerExamples.wrong_check_reuses_incorrect_return_check_model

theorem null_pointer_a_performed_wrong_check_is_not_the_unchecked_chain : (
¬CWE.UncheckedNullReturnDereference
    CWE.NullPointerExamples.wrongContext.chainModel CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.a_performed_wrong_check_is_not_the_unchecked_chain

theorem null_pointer_whole_wrong_check_caller_reaches_actual_null_read : (
(CWE.NullPointerProtocol.run
      CWE.NullPointerProtocol.wrongCheck CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
      (CWE.NullPointerProtocol.Function.lookup 9) CWE.TypedResourceProtocol.Command.scalar).snd =
  CWE.NullPointerProtocol.Result.read CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.whole_wrong_check_caller_reaches_actual_null_read

theorem null_pointer_ignoring_a_correct_check_is_still_null_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.ignoredContext.model CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.ignoring_a_correct_check_is_still_null_dereference

theorem null_pointer_ignored_correct_check_is_not_missing_check_chain : (
¬CWE.UncheckedNullReturnDereference
    CWE.NullPointerExamples.ignoredContext.chainModel CWE.NullPointerExamples.failedCall
    CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.ignored_correct_check_is_not_missing_check_chain

theorem null_pointer_direct_null_dereference_needs_no_function_failure : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.literalContext.model CWE.NullPointerExamples.literalRead
) :=
CWE.NullPointerExamples.direct_null_dereference_needs_no_function_failure

theorem null_pointer_no_call_means_no_unchecked_return_chain : (
∀ (call : CWE.NullPointerProtocol.Call),
  ¬CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.literalContext.chainModel call
      CWE.NullPointerExamples.literalRead
) :=
CWE.NullPointerExamples.no_call_means_no_unchecked_return_chain

theorem null_pointer_legitimate_null_return_can_still_be_misused_by_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.pureContext.model CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.legitimate_null_return_can_still_be_misused_by_dereference

theorem null_pointer_successful_pure_null_return_is_not_failure_chain : (
¬CWE.UncheckedNullReturnDereference
    CWE.NullPointerExamples.pureContext.chainModel CWE.NullPointerExamples.pureCall CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.successful_pure_null_return_is_not_failure_chain

theorem null_pointer_both_leaf_weaknesses_without_the_actual_chain : (
CWE.UncheckedReturnValue
    CWE.NullPointerExamples.unrelatedContext.returnChecks CWE.NullPointerExamples.failedCall ∧
  CWE.NullPointerDereference CWE.NullPointerExamples.unrelatedContext.model CWE.NullPointerExamples.secondRead ∧
    ¬CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.unrelatedContext.chainModel
        CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.secondRead
) :=
CWE.NullPointerExamples.both_leaf_weaknesses_without_the_actual_chain

theorem null_pointer_equal_null_values_do_not_prove_same_source : (
CWE.NullPointerExamples.failedCall.value =
    CWE.NullPointerExamples.secondPureCall.value ∧
  CWE.NullPointerExamples.secondRead.source ≠ Option.some CWE.NullPointerExamples.failedCall.occurrence
) :=
CWE.NullPointerExamples.equal_null_values_do_not_prove_same_source

theorem null_pointer_checked_caller_has_real_nonnull_read_value : (
(CWE.NullPointerProtocol.run
      CWE.NullPointerProtocol.checked CWE.NullPointerExamples.validEnvironment CWE.NullPointerExamples.allocatedState
      (CWE.NullPointerProtocol.Function.lookup 7) CWE.TypedResourceProtocol.Command.scalar).snd =
  CWE.NullPointerProtocol.Result.read CWE.NullPointerExamples.validRead
) :=
CWE.NullPointerExamples.checked_caller_has_real_nonnull_read_value

theorem null_pointer_nonnull_read_reuses_real_core_access : (
CWE.NullPointerExamples.validRead.core =
    Option.some CWE.NullPointerExamples.validCoreRead ∧
  CWE.NullPointerExamples.validCoreRead.outcome = CWE.TypedResourceProtocol.ReadOutcome.value 42
) :=
CWE.NullPointerExamples.nonnull_read_reuses_real_core_access

theorem null_pointer_checked_actual_read_excludes_null_dereference : (
¬CWE.NullPointerDereference
    CWE.NullPointerExamples.validContext.model CWE.NullPointerExamples.validRead
) :=
CWE.NullPointerExamples.checked_actual_read_excludes_null_dereference

theorem null_pointer_checked_actual_read_excludes_every_null_return_chain : (
∀
  (call : CWE.NullPointerProtocol.Call),
  ¬CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.validContext.chainModel call
      CWE.NullPointerExamples.validRead
) :=
CWE.NullPointerExamples.checked_actual_read_excludes_every_null_return_chain

theorem null_pointer_unchecked_success_is_return_defect_without_null_chain : (
CWE.UncheckedReturnValue
    CWE.NullPointerExamples.uncheckedValidContext.returnChecks CWE.NullPointerExamples.validCall ∧
  ¬CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.uncheckedValidContext.chainModel
      CWE.NullPointerExamples.validCall CWE.NullPointerExamples.uncheckedValidRead
) :=
CWE.NullPointerExamples.unchecked_success_is_return_defect_without_null_chain

theorem null_pointer_no_completed_return_is_not_a_null_return : (
CWE.NullPointerExamples.noReturnCall.value =
    Option.none ∧
  (CWE.NullPointerProtocol.uncheckedRead CWE.NullPointerExamples.environment CWE.NullPointerExamples.noReturnState
        CWE.NullPointerExamples.failedRequest).snd =
    CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.noReturnedValue
) :=
CWE.NullPointerExamples.no_completed_return_is_not_a_null_return

theorem null_pointer_no_completed_return_is_not_unchecked_return : (
¬CWE.UncheckedReturnValue
    CWE.NullPointerExamples.noReturnContext.returnChecks CWE.NullPointerExamples.noReturnCall
) :=
CWE.NullPointerExamples.no_completed_return_is_not_unchecked_return

theorem null_pointer_no_completed_return_cannot_form_chain_to_unrelated_null_read : (
¬CWE.UncheckedNullReturnDereference
    CWE.NullPointerExamples.noReturnContext.chainModel CWE.NullPointerExamples.noReturnCall
    CWE.NullPointerExamples.afterNoReturnRead
) :=
CWE.NullPointerExamples.no_completed_return_cannot_form_chain_to_unrelated_null_read

theorem null_pointer_throwing_caller_stops_without_dereferencing : (
(CWE.NullPointerProtocol.run
        CWE.NullPointerProtocol.unchecked CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
        CWE.NullPointerProtocol.Function.noReturn CWE.TypedResourceProtocol.Command.scalar).snd =
    CWE.NullPointerProtocol.Result.stopped CWE.NullPointerProtocol.Failure.producerException ∧
  (CWE.NullPointerProtocol.run CWE.NullPointerProtocol.unchecked CWE.NullPointerExamples.environment
          CWE.NullPointerProtocol.initial CWE.NullPointerProtocol.Function.noReturn
          CWE.TypedResourceProtocol.Command.scalar).fst.reads =
    []
) :=
CWE.NullPointerExamples.throwing_caller_stops_without_dereferencing

theorem null_pointer_known_undefined_still_has_actual_null_dereference : (
CWE.NullPointerDereference
  CWE.NullPointerExamples.undefinedContext.model CWE.NullPointerExamples.undefinedRead
) :=
CWE.NullPointerExamples.known_undefined_still_has_actual_null_dereference

theorem null_pointer_known_undefined_still_has_the_actual_return_chain : (
CWE.UncheckedNullReturnDereference
  CWE.NullPointerExamples.undefinedContext.chainModel CWE.NullPointerExamples.failedCall
  CWE.NullPointerExamples.undefinedRead
) :=
CWE.NullPointerExamples.known_undefined_still_has_the_actual_return_chain

theorem null_pointer_undefined_does_not_preserve_a_known_post_heap : (
(CWE.NullPointerProtocol.uncheckedRead
        CWE.NullPointerExamples.undefinedEnvironment CWE.NullPointerExamples.failedState
        CWE.NullPointerExamples.failedRequest).fst.heap =
  Option.none
) :=
CWE.NullPointerExamples.undefined_does_not_preserve_a_known_post_heap

theorem null_pointer_old_snapshot_cannot_be_used_after_undefined : (
(CWE.NullPointerProtocol.uncheckedRead
      CWE.NullPointerExamples.undefinedEnvironment
      (CWE.NullPointerProtocol.uncheckedRead CWE.NullPointerExamples.undefinedEnvironment
          CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).fst
      CWE.NullPointerExamples.literalRequest).snd =
  CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownHeap
) :=
CWE.NullPointerExamples.old_snapshot_cannot_be_used_after_undefined

theorem null_pointer_allocation_cannot_recover_a_default_heap_after_undefined : (
(CWE.NullPointerProtocol.allocate
      CWE.NullPointerExamples.undefinedEnvironment
      (CWE.NullPointerProtocol.uncheckedRead CWE.NullPointerExamples.undefinedEnvironment
          CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).fst
      CWE.NullPointerExamples.allocation).snd =
  CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownHeap
) :=
CWE.NullPointerExamples.allocation_cannot_recover_a_default_heap_after_undefined

theorem null_pointer_missing_pointer_observation_is_not_null : (
∀
  (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerProtocol.observePointer Option.none history =
    (Except.error CWE.NullPointerProtocol.Failure.unknownPointer,
      history ++ [CWE.NullPointerProtocol.Failure.unknownPointer])
) :=
CWE.NullPointerExamples.missing_pointer_observation_is_not_null

theorem null_pointer_explicit_null_is_a_known_pointer_value : (
∀ (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerProtocol.observePointer (Option.some CWE.NullPointerProtocol.Nullable.null) history =
    (Except.ok CWE.NullPointerProtocol.Nullable.null, history)
) :=
CWE.NullPointerExamples.explicit_null_is_a_known_pointer_value

theorem null_pointer_missing_outcome_is_not_fault_or_undefined : (
∀
  (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerExamples.failedContext.observeOutcome Option.none history =
    (Except.error CWE.NullPointerProtocol.Failure.unknownOutcome,
      history ++ [CWE.NullPointerProtocol.Failure.unknownOutcome])
) :=
CWE.NullPointerExamples.missing_outcome_is_not_fault_or_undefined

theorem null_pointer_actual_null_fault_is_known_observation : (
∀ (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerExamples.failedContext.observeOutcome (Option.some CWE.NullPointerProtocol.ReadOutcome.nullFault)
      history =
    (Except.ok CWE.NullPointerProtocol.ReadOutcome.nullFault, history)
) :=
CWE.NullPointerExamples.actual_null_fault_is_known_observation

theorem null_pointer_actual_undefined_is_known_observation : (
∀ (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerExamples.undefinedContext.observeOutcome (Option.some CWE.NullPointerProtocol.ReadOutcome.undefined)
      history =
    (Except.ok CWE.NullPointerProtocol.ReadOutcome.undefined, history)
) :=
CWE.NullPointerExamples.actual_undefined_is_known_observation

theorem null_pointer_invented_word_is_inconsistent_observation : (
∀
  (history : List CWE.NullPointerProtocol.Failure),
  CWE.NullPointerExamples.failedContext.observeOutcome (Option.some (CWE.NullPointerProtocol.ReadOutcome.value 42))
      history =
    (Except.error CWE.NullPointerProtocol.Failure.inconsistentOutcome,
      history ++ [CWE.NullPointerProtocol.Failure.inconsistentOutcome])
) :=
CWE.NullPointerExamples.invented_word_is_inconsistent_observation

theorem null_pointer_unknown_resolver_is_not_a_failed_null_return : (
(CWE.NullPointerProtocol.produce
        (let __src := CWE.NullPointerExamples.environment;
        { heap := __src.heap, resolver := Option.none, nullBehavior := __src.nullBehavior })
        CWE.NullPointerProtocol.initial (CWE.NullPointerProtocol.Function.lookup 9)).snd =
    CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownResolver ∧
  (CWE.NullPointerProtocol.produce
          (let __src := CWE.NullPointerExamples.environment;
          { heap := __src.heap, resolver := Option.none, nullBehavior := __src.nullBehavior })
          CWE.NullPointerProtocol.initial (CWE.NullPointerProtocol.Function.lookup 9)).fst.calls =
    []
) :=
CWE.NullPointerExamples.unknown_resolver_is_not_a_failed_null_return

theorem null_pointer_known_empty_resolver_has_actual_failed_null_return : (
(CWE.NullPointerProtocol.produce
      CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
      (CWE.NullPointerProtocol.Function.lookup 9)).snd =
  CWE.NullPointerProtocol.Result.called CWE.NullPointerExamples.failedCall
) :=
CWE.NullPointerExamples.known_empty_resolver_has_actual_failed_null_return

theorem null_pointer_unknown_null_behavior_is_not_an_actual_fault : (
(CWE.NullPointerProtocol.uncheckedRead
        (let __src := CWE.NullPointerExamples.environment;
        { heap := __src.heap, resolver := __src.resolver, nullBehavior := Option.none })
        CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).snd =
    CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownNullBehavior ∧
  (CWE.NullPointerProtocol.uncheckedRead
          (let __src := CWE.NullPointerExamples.environment;
          { heap := __src.heap, resolver := __src.resolver, nullBehavior := Option.none })
          CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).fst.reads =
    []
) :=
CWE.NullPointerExamples.unknown_null_behavior_is_not_an_actual_fault

theorem null_pointer_missing_operand_is_not_literal_null : (
(CWE.NullPointerProtocol.uncheckedRead
      CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial
      { operand := CWE.NullPointerProtocol.Operand.literal Option.none,
        command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownPointer
) :=
CWE.NullPointerExamples.missing_operand_is_not_literal_null

theorem null_pointer_invented_source_call_is_not_a_returned_null : (
(CWE.NullPointerProtocol.uncheckedRead
      CWE.NullPointerExamples.environment CWE.NullPointerExamples.failedState
      { operand := CWE.NullPointerProtocol.Operand.returned 99,
        command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.unknownCall
) :=
CWE.NullPointerExamples.invented_source_call_is_not_a_returned_null

theorem null_pointer_duplicate_check_does_not_overwrite_original_decision : (
(CWE.NullPointerProtocol.check
        CWE.NullPointerProtocol.CheckMode.wrongFalse CWE.NullPointerExamples.ignoredState 0).snd =
    CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.duplicateCheck ∧
  (CWE.NullPointerProtocol.check CWE.NullPointerProtocol.CheckMode.wrongFalse CWE.NullPointerExamples.ignoredState
          0).fst.checks =
    CWE.NullPointerExamples.ignoredState.checks
) :=
CWE.NullPointerExamples.duplicate_check_does_not_overwrite_original_decision

theorem null_pointer_missing_configured_check_is_an_explicit_error : (
(CWE.NullPointerProtocol.unchecked.check
      CWE.NullPointerExamples.failedState 0).snd =
  CWE.NullPointerProtocol.Result.refused CWE.NullPointerProtocol.Failure.checkNotConfigured
) :=
CWE.NullPointerExamples.missing_configured_check_is_an_explicit_error

theorem null_pointer_nonnull_released_pointer_is_not_silently_null : (
(CWE.NullPointerProtocol.uncheckedRead
      CWE.NullPointerExamples.validEnvironment CWE.NullPointerExamples.releasedState
      {
        operand :=
          CWE.NullPointerProtocol.Operand.literal
            (Option.some (CWE.NullPointerProtocol.Nullable.pointer CWE.NullPointerExamples.pointer)),
        command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.NullPointerProtocol.Result.refused
    (CWE.NullPointerProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.released)
) :=
CWE.NullPointerExamples.nonnull_released_pointer_is_not_silently_null

theorem null_pointer_address_reuse_does_not_repair_the_old_lifetime : (
(CWE.NullPointerProtocol.uncheckedRead
      CWE.NullPointerExamples.validEnvironment CWE.NullPointerExamples.reusedState
      {
        operand :=
          CWE.NullPointerProtocol.Operand.literal
            (Option.some (CWE.NullPointerProtocol.Nullable.pointer CWE.NullPointerExamples.pointer)),
        command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.NullPointerProtocol.Result.refused
    (CWE.NullPointerProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.staleLifetime)
) :=
CWE.NullPointerExamples.address_reuse_does_not_repair_the_old_lifetime

theorem null_pointer_successful_release_reuses_actual_heap_effect : (
(CWE.NullPointerProtocol.release
        CWE.NullPointerExamples.allocatedState CWE.NullPointerExamples.pointer).snd =
    CWE.NullPointerProtocol.Result.released ∧
  Option.map (fun heap => Option.map CWE.TypedResourceProtocol.Resource.live heap.resources.head?)
      (CWE.NullPointerProtocol.release CWE.NullPointerExamples.allocatedState
            CWE.NullPointerExamples.pointer).fst.heap =
    Option.some (Option.some Bool.false)
) :=
CWE.NullPointerExamples.successful_release_reuses_actual_heap_effect

theorem null_pointer_producer_error_preserves_complete_audit_prefix : (
∀
  (history : List CWE.NullPointerProtocol.Audit),
  (CWE.NullPointerProtocol.produce
          (let __src := CWE.NullPointerExamples.environment;
          { heap := __src.heap, resolver := Option.none, nullBehavior := __src.nullBehavior })
          (let __src := CWE.NullPointerProtocol.initial;
          { heap := __src.heap, calls := __src.calls, checks := __src.checks, reads := __src.reads, audit := history })
          (CWE.NullPointerProtocol.Function.lookup 9)).fst.audit =
    history ++
      [{ occurrence := history.length, source := Option.none,
          outcome := CWE.NullPointerProtocol.AuditOutcome.refused CWE.NullPointerProtocol.Failure.unknownResolver }]
) :=
CWE.NullPointerExamples.producer_error_preserves_complete_audit_prefix

theorem null_pointer_read_guard_error_preserves_complete_audit_prefix : (
∀
  (history : List CWE.NullPointerProtocol.Audit),
  (CWE.NullPointerProtocol.read CWE.NullPointerExamples.environment
          (let __src := CWE.NullPointerExamples.failedState;
          { heap := __src.heap, calls := __src.calls, checks := __src.checks, reads := __src.reads, audit := history })
          CWE.NullPointerExamples.failedRequest).fst.audit =
    history ++
      [{ occurrence := history.length, source := Option.some 0,
          outcome := CWE.NullPointerProtocol.AuditOutcome.refused CWE.NullPointerProtocol.Failure.nullGuard }]
) :=
CWE.NullPointerExamples.read_guard_error_preserves_complete_audit_prefix

theorem null_pointer_checked_read_nonnull : (
∀ {environment : CWE.NullPointerProtocol.Environment}
  {state : CWE.NullPointerProtocol.State} {request : CWE.NullPointerProtocol.Request}
  {execution : CWE.NullPointerProtocol.Read},
  (CWE.NullPointerProtocol.read environment state request).snd = CWE.NullPointerProtocol.Result.read execution →
    execution.pointer ≠ CWE.NullPointerProtocol.Nullable.null
) :=
CWE.NullPointerProtocol.checked_read_nonnull

theorem null_pointer_checked_context_excludes_nullPointerDereference : (
∀
  {program : CWE.NullPointerProtocol.Program} {environment : CWE.NullPointerProtocol.Environment}
  (context : CWE.NullPointerProtocol.ReadContext program environment),
  program.readMode = CWE.TypedResourceProtocol.Mode.checked →
    ∀ (site : CWE.NullPointerProtocol.Read), ¬CWE.NullPointerDereference context.model site
) :=
CWE.NullPointerProtocol.checked_context_excludes_nullPointerDereference

theorem null_pointer_checked_run_nonnull : (
∀ {environment : CWE.NullPointerProtocol.Environment}
  {state : CWE.NullPointerProtocol.State} {function : CWE.NullPointerProtocol.Function}
  {command : CWE.TypedResourceProtocol.Command} {execution : CWE.NullPointerProtocol.Read},
  (CWE.NullPointerProtocol.run CWE.NullPointerProtocol.checked environment state function command).snd =
      CWE.NullPointerProtocol.Result.read execution →
    execution.pointer ≠ CWE.NullPointerProtocol.Nullable.null
) :=
CWE.NullPointerProtocol.checked_run_nonnull

end VulnologyTests.Proofs.UncheckedNull
