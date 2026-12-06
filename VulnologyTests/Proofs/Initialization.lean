import Vulnology.CWE.Initialization

namespace VulnologyTests.Proofs.Initialization

theorem initialization_real_origin_has_machine_assigned_lifetime : (
(CWE.InitializationProtocol.create
      CWE.InitializationExamples.environment CWE.InitializationProtocol.initial
      CWE.InitializationExamples.rawRequest).snd =
  CWE.InitializationProtocol.Result.created CWE.InitializationExamples.pointer
) :=
CWE.InitializationExamples.real_origin_has_machine_assigned_lifetime

theorem initialization_raw_storage_is_known_uninitialized : (
CWE.InitializationProtocol.initializationState
    CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state CWE.InitializationExamples.cell =
  Except.ok CWE.InitializationState.uninitialized
) :=
CWE.InitializationExamples.raw_storage_is_known_uninitialized

theorem initialization_missing_critical_resource_needs_no_use : (
CWE.MissingResourceInitialization
  CWE.InitializationExamples.raw.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_critical_resource_needs_no_use

theorem initialization_missing_critical_variable_needs_no_use : (
CWE.MissingVariableInitialization
  CWE.InitializationExamples.raw.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_critical_variable_needs_no_use

theorem initialization_missing_resource_really_has_no_use : (
CWE.InitializationExamples.raw.state.uses = []
) :=
CWE.InitializationExamples.missing_resource_really_has_no_use

theorem initialization_missing_initialization_violates_complete_contract : (
CWE.ImproperInitialization
  CWE.InitializationExamples.raw.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_initialization_violates_complete_contract

theorem initialization_actual_read_of_same_uninitialized_cell : (
CWE.UseOfUninitializedResource
  CWE.InitializationExamples.rawContext.model CWE.InitializationExamples.rawUse
) :=
CWE.InitializationExamples.actual_read_of_same_uninitialized_cell

theorem initialization_same_variable_use_has_indeterminate_result : (
CWE.UseOfUninitializedVariable
  CWE.InitializationExamples.rawContext.model CWE.InitializationExamples.rawUse
) :=
CWE.InitializationExamples.same_variable_use_has_indeterminate_result

theorem initialization_real_indeterminate_read_preserves_actual_bits : (
(CWE.InitializationProtocol.uncheckedRead
      CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
      CWE.InitializationExamples.readRequest).snd =
  CWE.InitializationProtocol.Result.used CWE.InitializationExamples.rawUse
) :=
CWE.InitializationExamples.real_indeterminate_read_preserves_actual_bits

theorem initialization_checked_raw_read_refuses_before_actual_use : (
(CWE.InitializationProtocol.read
        CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
        CWE.InitializationExamples.readRequest).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.uninitializedGuard ∧
  (CWE.InitializationProtocol.read CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
          CWE.InitializationExamples.readRequest).fst.uses =
    []
) :=
CWE.InitializationExamples.checked_raw_read_refuses_before_actual_use

theorem initialization_explicit_zero_really_changes_same_heap_word : (
Option.map
    CWE.TypedResourceProtocol.Resource.words
    (CWE.InitializationExamples.correct.state.heap.bind fun heap =>
      CWE.TypedResourceProtocol.lookupAddress heap.resources 10) =
  Option.some [0]
) :=
CWE.InitializationExamples.explicit_zero_really_changes_same_heap_word

theorem initialization_explicit_zero_has_real_assignment_evidence : (
CWE.InitializationProtocol.lookupAssignment
    CWE.InitializationExamples.correct.state.assignments 1 0 =
  Option.some
    { occurrence := 1, lifetime := 1, index := 0, previous := Option.some 77, value := 0,
      kind := CWE.InitializationProtocol.AssignmentKind.explicit }
) :=
CWE.InitializationExamples.explicit_zero_has_real_assignment_evidence

theorem initialization_explicit_correct_zero_is_initialized : (
CWE.InitializationProtocol.initializationState
    CWE.InitializationExamples.environment CWE.InitializationExamples.correct.state CWE.InitializationExamples.cell =
  Except.ok CWE.InitializationState.initialized
) :=
CWE.InitializationExamples.explicit_correct_zero_is_initialized

theorem initialization_explicit_correct_zero_meets_full_contract : (
CWE.InitializationProtocol.approved
    CWE.InitializationExamples.environment CWE.InitializationExamples.correct.state CWE.InitializationExamples.whole =
  Except.ok Bool.true
) :=
CWE.InitializationExamples.explicit_correct_zero_meets_full_contract

theorem initialization_correct_zero_is_not_improper_initialization : (
¬CWE.ImproperInitialization
    CWE.InitializationExamples.correct.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.correct_zero_is_not_improper_initialization

theorem initialization_correct_zero_is_not_missing_initialization : (
¬CWE.MissingVariableInitialization
    CWE.InitializationExamples.correct.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.correct_zero_is_not_missing_initialization

theorem initialization_correct_zero_attempt_is_not_incorrect : (
¬CWE.IncorrectResourceInitialization
    CWE.InitializationExamples.correctContext.model CWE.InitializationExamples.zeroAttempt
) :=
CWE.InitializationExamples.correct_zero_attempt_is_not_incorrect

theorem initialization_repaired_read_really_returns_zero : (
(CWE.InitializationProtocol.read
      CWE.InitializationExamples.environment CWE.InitializationExamples.checkedCorrect.state
      CWE.InitializationExamples.readRequest).snd =
  CWE.InitializationProtocol.Result.used CWE.InitializationExamples.zeroUse
) :=
CWE.InitializationExamples.repaired_read_really_returns_zero

theorem initialization_repaired_valid_read_excludes_uninitialized_resource : (
¬CWE.UseOfUninitializedResource
    CWE.InitializationExamples.zeroUseContext.model CWE.InitializationExamples.zeroUse
) :=
CWE.InitializationExamples.repaired_valid_read_excludes_uninitialized_resource

theorem initialization_repaired_valid_read_excludes_uninitialized_variable : (
¬CWE.UseOfUninitializedVariable
    CWE.InitializationExamples.zeroUseContext.model CWE.InitializationExamples.zeroUse
) :=
CWE.InitializationExamples.repaired_valid_read_excludes_uninitialized_variable

theorem initialization_wrong_explicit_value_is_initialized_but_incorrect : (
CWE.InitializationProtocol.initializationState
      CWE.InitializationExamples.environment CWE.InitializationExamples.wrong.state CWE.InitializationExamples.whole =
    Except.ok CWE.InitializationState.initialized ∧
  CWE.InitializationProtocol.approved CWE.InitializationExamples.environment CWE.InitializationExamples.wrong.state
      CWE.InitializationExamples.whole =
    Except.ok Bool.false
) :=
CWE.InitializationExamples.wrong_explicit_value_is_initialized_but_incorrect

theorem initialization_wrong_initializer_is_real_incorrect_attempt : (
CWE.IncorrectResourceInitialization
  CWE.InitializationExamples.wrongContext.model CWE.InitializationExamples.wrongAttempt
) :=
CWE.InitializationExamples.wrong_initializer_is_real_incorrect_attempt

theorem initialization_wrong_initializer_violates_independent_class_contract : (
CWE.ImproperInitialization
  CWE.InitializationExamples.wrong.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.wrong_initializer_violates_independent_class_contract

theorem initialization_incorrect_is_not_missing_initialization : (
¬CWE.MissingResourceInitialization
    CWE.InitializationExamples.wrong.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.incorrect_is_not_missing_initialization

theorem initialization_checked_initializer_refuses_incorrect_completion : (
(CWE.InitializationProtocol.initializeResource
      CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
      CWE.InitializationExamples.wrongInitializer).snd =
  CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.incorrectInitialization
) :=
CWE.InitializationExamples.checked_initializer_refuses_incorrect_completion

theorem initialization_refused_incorrect_completion_keeps_real_store_and_error : (
(CWE.InitializationProtocol.initializeResource
          CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
          CWE.InitializationExamples.wrongInitializer).fst.attempts =
    [] ∧
  CWE.InitializationProtocol.lookupAssignment
      (CWE.InitializationProtocol.initializeResource CWE.InitializationExamples.environment
            CWE.InitializationExamples.raw.state CWE.InitializationExamples.wrongInitializer).fst.assignments
      1 0 =
    Option.some
      { occurrence := 1, lifetime := 1, index := 0, previous := Option.some 77, value := 9,
        kind := CWE.InitializationProtocol.AssignmentKind.explicit }
) :=
CWE.InitializationExamples.refused_incorrect_completion_keeps_real_store_and_error

theorem initialization_partial_initialization_changes_only_real_selected_cell : (
Option.map
    CWE.TypedResourceProtocol.Resource.words
    (CWE.InitializationExamples.partiallyInitialized.state.heap.bind fun heap =>
      CWE.TypedResourceProtocol.lookupAddress heap.resources 20) =
  Option.some [0, 88]
) :=
CWE.InitializationExamples.partial_initialization_changes_only_real_selected_cell

theorem initialization_partial_initialization_keeps_per_cell_knowledge : (
CWE.InitializationProtocol.initializationState
      CWE.InitializationExamples.environment CWE.InitializationExamples.partiallyInitialized.state
      { lifetime := 1, cell := Option.some 0 } =
    Except.ok CWE.InitializationState.initialized ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
        CWE.InitializationExamples.partiallyInitialized.state { lifetime := 1, cell := Option.some 1 } =
      Except.ok CWE.InitializationState.uninitialized ∧
    CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
        CWE.InitializationExamples.partiallyInitialized.state CWE.InitializationExamples.whole =
      Except.ok CWE.InitializationState.uninitialized
) :=
CWE.InitializationExamples.partial_initialization_keeps_per_cell_knowledge

theorem initialization_missing_second_field_is_still_missing_resource : (
CWE.MissingResourceInitialization
  CWE.InitializationExamples.partiallyInitialized.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.missing_second_field_is_still_missing_resource

theorem initialization_partial_completed_initializer_is_incorrect : (
CWE.IncorrectResourceInitialization
  CWE.InitializationExamples.partialContext.model CWE.InitializationExamples.partialAttempt
) :=
CWE.InitializationExamples.partial_completed_initializer_is_incorrect

theorem initialization_actual_use_of_partial_uninitialized_field : (
CWE.UseOfUninitializedResource
  CWE.InitializationExamples.secondContext.model CWE.InitializationExamples.secondUse
) :=
CWE.InitializationExamples.actual_use_of_partial_uninitialized_field

theorem initialization_other_initialized_field_cannot_substitute_for_this_use : (
CWE.InitializationExamples.secondContext.target =
    { lifetime := 1, cell := Option.some 1 } ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
      CWE.InitializationExamples.partiallyInitialized.state { lifetime := 1, cell := Option.some 0 } =
    Except.ok CWE.InitializationState.initialized
) :=
CWE.InitializationExamples.other_initialized_field_cannot_substitute_for_this_use

theorem initialization_reading_initialized_field_succeeds_after_partial_setup : (
(CWE.InitializationProtocol.read
      CWE.InitializationExamples.environment CWE.InitializationExamples.partiallyInitialized.state
      { pointer := CWE.InitializationExamples.pairPointer, command := CWE.TypedResourceProtocol.Command.field 0 }).snd =
  CWE.InitializationProtocol.Result.used
    { occurrence := 3,
      request :=
        { pointer := CWE.InitializationExamples.pairPointer, command := CWE.TypedResourceProtocol.Command.field 0 },
      index := 0,
      core :=
        { occurrence := 1, resource := CWE.InitializationExamples.pairResource,
          request :=
            { pointer := CWE.InitializationExamples.pairPointer, command := CWE.TypedResourceProtocol.Command.field 0 },
          outcome := CWE.TypedResourceProtocol.ReadOutcome.value 0 },
      outcome := CWE.InitializationProtocol.UseOutcome.value 0 }
) :=
CWE.InitializationExamples.reading_initialized_field_succeeds_after_partial_setup

theorem initialization_physical_automatic_zero_is_not_product_initialization : (
CWE.InitializationProtocol.initializationState
      CWE.InitializationExamples.environment CWE.InitializationExamples.automatic.state
      CWE.InitializationExamples.cell =
    Except.ok CWE.InitializationState.uninitialized ∧
  Option.map CWE.TypedResourceProtocol.Resource.words
      (CWE.InitializationExamples.automatic.state.heap.bind fun heap =>
        CWE.TypedResourceProtocol.lookupAddress heap.resources 10) =
    Option.some [0]
) :=
CWE.InitializationExamples.physical_automatic_zero_is_not_product_initialization

theorem initialization_automatic_zero_still_has_missing_variable_initialization : (
CWE.MissingVariableInitialization
  CWE.InitializationExamples.automatic.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.automatic_zero_still_has_missing_variable_initialization

theorem initialization_approved_automatic_initializer_really_completes : (
CWE.InitializationProtocol.initializationState
      CWE.InitializationExamples.environment CWE.InitializationExamples.acceptedAutomatic.state
      CWE.InitializationExamples.whole =
    Except.ok CWE.InitializationState.initialized ∧
  CWE.InitializationProtocol.approved CWE.InitializationExamples.environment
        CWE.InitializationExamples.acceptedAutomatic.state CWE.InitializationExamples.whole =
      Except.ok Bool.true ∧
    CWE.InitializationProtocol.lookupAssignment CWE.InitializationExamples.acceptedAutomatic.state.assignments 1 0 =
      Option.some
        { occurrence := 0, lifetime := 1, index := 0, previous := Option.none, value := 0,
          kind := CWE.InitializationProtocol.AssignmentKind.automatic }
) :=
CWE.InitializationExamples.approved_automatic_initializer_really_completes

theorem initialization_automatic_permission_does_not_initialize_raw_storage : (
CWE.InitializationProtocol.initializationState
    CWE.InitializationExamples.environment
    (CWE.InitializationProtocol.create CWE.InitializationExamples.environment CWE.InitializationProtocol.initial
        (let __src := CWE.InitializationExamples.acceptedAutomaticRequest;
        { storage := __src.storage, specification := __src.specification,
          creation := CWE.InitializationProtocol.Creation.raw })).fst
    CWE.InitializationExamples.whole =
  Except.ok CWE.InitializationState.uninitialized
) :=
CWE.InitializationExamples.automatic_permission_does_not_initialize_raw_storage

theorem initialization_actual_language_default_can_have_unintended_result : (
CWE.UseOfUninitializedVariable
  CWE.InitializationExamples.defaultContext.model CWE.InitializationExamples.defaultUse
) :=
CWE.InitializationExamples.actual_language_default_can_have_unintended_result

theorem initialization_nonvariable_critical_resource_still_has_missing_initialization : (
CWE.MissingResourceInitialization
  CWE.InitializationExamples.buffer.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.nonvariable_critical_resource_still_has_missing_initialization

theorem initialization_nonvariable_resource_does_not_become_variable : (
¬CWE.MissingVariableInitialization
    CWE.InitializationExamples.buffer.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.nonvariable_resource_does_not_become_variable

theorem initialization_missing_critical_definition_keeps_critical_requirement : (
¬CWE.MissingResourceInitialization
    CWE.InitializationExamples.noncritical.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_critical_definition_keeps_critical_requirement

theorem initialization_actual_uninitialized_variable_use_needs_no_critical_label : (
CWE.UseOfUninitializedVariable
  CWE.InitializationExamples.noncriticalContext.model CWE.InitializationExamples.rawUse
) :=
CWE.InitializationExamples.actual_uninitialized_variable_use_needs_no_critical_label

theorem initialization_initialization_deadline_is_independent_of_creation : (
¬CWE.MissingResourceInitialization
    CWE.InitializationExamples.early.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.initialization_deadline_is_independent_of_creation

theorem initialization_partial_store_failure_preserves_actual_prefix : (
(CWE.InitializationProtocol.initializeResource
        CWE.InitializationExamples.environment CWE.InitializationExamples.pairRaw.state
        { pointer := CWE.InitializationExamples.pairPointer,
          assignments :=
            [(CWE.TypedResourceProtocol.Command.field 0, Option.some 0),
              (CWE.TypedResourceProtocol.Command.field 1, Option.none)] }).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.missingValue ∧
  CWE.InitializationProtocol.lookupAssignment
        (CWE.InitializationProtocol.initializeResource CWE.InitializationExamples.environment
              CWE.InitializationExamples.pairRaw.state
              { pointer := CWE.InitializationExamples.pairPointer,
                assignments :=
                  [(CWE.TypedResourceProtocol.Command.field 0, Option.some 0),
                    (CWE.TypedResourceProtocol.Command.field 1, Option.none)] }).fst.assignments
        1 0 =
      Option.some
        { occurrence := 1, lifetime := 1, index := 0, previous := Option.some 99, value := 0,
          kind := CWE.InitializationProtocol.AssignmentKind.explicit } ∧
    (CWE.InitializationProtocol.initializeResource CWE.InitializationExamples.environment
            CWE.InitializationExamples.pairRaw.state
            { pointer := CWE.InitializationExamples.pairPointer,
              assignments :=
                [(CWE.TypedResourceProtocol.Command.field 0, Option.some 0),
                  (CWE.TypedResourceProtocol.Command.field 1, Option.none)] }).fst.attempts =
      []
) :=
CWE.InitializationExamples.partial_store_failure_preserves_actual_prefix

theorem initialization_missing_assignment_value_is_never_zero : (
(CWE.InitializationProtocol.store
        CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
        { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
          value := Option.none }).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.missingValue ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
      (CWE.InitializationProtocol.store CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
          { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
            value := Option.none }).fst
      CWE.InitializationExamples.cell =
    Except.ok CWE.InitializationState.uninitialized
) :=
CWE.InitializationExamples.missing_assignment_value_is_never_zero

theorem initialization_unknown_specification_is_explicit_error : (
(CWE.InitializationProtocol.create
      (let __src := CWE.InitializationExamples.environment;
      { heap := __src.heap, specifications := Option.none, uninitializedBehavior := __src.uninitializedBehavior })
      CWE.InitializationProtocol.initial CWE.InitializationExamples.rawRequest).snd =
  CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.unknownSpecifications
) :=
CWE.InitializationExamples.unknown_specification_is_explicit_error

theorem initialization_unknown_existing_specification_is_not_uninitialized : (
CWE.InitializationProtocol.initializationState
    (let __src := CWE.InitializationExamples.environment;
    { heap := __src.heap, specifications := Option.none, uninitializedBehavior := __src.uninitializedBehavior })
    CWE.InitializationExamples.raw.state CWE.InitializationExamples.cell =
  Except.error CWE.InitializationProtocol.Failure.unknownSpecifications
) :=
CWE.InitializationExamples.unknown_existing_specification_is_not_uninitialized

theorem initialization_unknown_target_is_not_uninitialized : (
CWE.InitializationProtocol.knowledge
    CWE.InitializationExamples.environment CWE.InitializationProtocol.initial CWE.InitializationExamples.cell =
  Option.none
) :=
CWE.InitializationExamples.unknown_target_is_not_uninitialized

theorem initialization_unknown_uninitialized_behavior_is_not_a_default_result : (
(CWE.InitializationProtocol.uncheckedRead
        (let __src := CWE.InitializationExamples.environment;
        { heap := __src.heap, specifications := __src.specifications, uninitializedBehavior := Option.none })
        CWE.InitializationExamples.raw.state CWE.InitializationExamples.readRequest).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.unknownUninitializedBehavior ∧
  (CWE.InitializationProtocol.uncheckedRead
          (let __src := CWE.InitializationExamples.environment;
          { heap := __src.heap, specifications := __src.specifications, uninitializedBehavior := Option.none })
          CWE.InitializationExamples.raw.state CWE.InitializationExamples.readRequest).fst.uses =
    []
) :=
CWE.InitializationExamples.unknown_uninitialized_behavior_is_not_a_default_result

theorem initialization_known_undefined_is_still_actual_uninitialized_use : (
CWE.UseOfUninitializedResource
  CWE.InitializationExamples.undefinedContext.model CWE.InitializationExamples.undefinedUse
) :=
CWE.InitializationExamples.known_undefined_is_still_actual_uninitialized_use

theorem initialization_undefined_does_not_restore_old_heap_or_initialization : (
CWE.InitializationExamples.afterUndefined.state.heap =
    Option.none ∧
  CWE.InitializationProtocol.knowledge CWE.InitializationExamples.undefinedEnvironment
      CWE.InitializationExamples.afterUndefined.state CWE.InitializationExamples.cell =
    Option.none
) :=
CWE.InitializationExamples.undefined_does_not_restore_old_heap_or_initialization

theorem initialization_no_stores_or_allocations_resume_after_undefined : (
(CWE.InitializationProtocol.store
        CWE.InitializationExamples.undefinedEnvironment CWE.InitializationExamples.afterUndefined.state
        { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
          value := Option.some 0 }).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.unknownHeap ∧
  (CWE.InitializationProtocol.create CWE.InitializationExamples.undefinedEnvironment
        CWE.InitializationExamples.afterUndefined.state CWE.InitializationExamples.rawRequest).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.unknownHeap
) :=
CWE.InitializationExamples.no_stores_or_allocations_resume_after_undefined

theorem initialization_absent_observation_keeps_prior_error_history : (
CWE.InitializationExamples.raw.observeState
    CWE.InitializationExamples.cell Option.none [CWE.InitializationProtocol.Failure.missingValue] =
  (Except.error CWE.InitializationProtocol.Failure.unknownObservation,
    [CWE.InitializationProtocol.Failure.missingValue, CWE.InitializationProtocol.Failure.unknownObservation])
) :=
CWE.InitializationExamples.absent_observation_keeps_prior_error_history

theorem initialization_contradictory_observation_is_retained_error : (
CWE.InitializationExamples.raw.observeState
    CWE.InitializationExamples.cell (Option.some CWE.InitializationState.initialized)
    [CWE.InitializationProtocol.Failure.missingValue] =
  (Except.error CWE.InitializationProtocol.Failure.inconsistentObservation,
    [CWE.InitializationProtocol.Failure.missingValue, CWE.InitializationProtocol.Failure.inconsistentObservation])
) :=
CWE.InitializationExamples.contradictory_observation_is_retained_error

theorem initialization_actual_initialized_observation_is_available : (
CWE.InitializationExamples.correct.observeState
    CWE.InitializationExamples.cell (Option.some CWE.InitializationState.initialized)
    [CWE.InitializationProtocol.Failure.missingValue] =
  (Except.ok CWE.InitializationState.initialized, [CWE.InitializationProtocol.Failure.missingValue])
) :=
CWE.InitializationExamples.actual_initialized_observation_is_available

theorem initialization_unknown_target_observation_does_not_default_to_uninitialized : (
(CWE.InitializationExamples.start
        CWE.InitializationProtocol.checked CWE.InitializationExamples.environment).observeState
    CWE.InitializationExamples.cell (Option.some CWE.InitializationState.uninitialized)
    [CWE.InitializationProtocol.Failure.missingValue] =
  (Except.error CWE.InitializationProtocol.Failure.unknownObject,
    [CWE.InitializationProtocol.Failure.missingValue, CWE.InitializationProtocol.Failure.unknownObject])
) :=
CWE.InitializationExamples.unknown_target_observation_does_not_default_to_uninitialized

theorem initialization_real_release_keeps_original_lifetime_inactive : (
(CWE.InitializationProtocol.release
        CWE.InitializationExamples.correct.state CWE.InitializationExamples.pointer).snd =
    CWE.InitializationProtocol.Result.released ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
      CWE.InitializationExamples.released.state CWE.InitializationExamples.cell =
    Except.error (CWE.InitializationProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.released)
) :=
CWE.InitializationExamples.real_release_keeps_original_lifetime_inactive

theorem initialization_address_reuse_does_not_borrow_old_initialization : (
(CWE.InitializationProtocol.create
        CWE.InitializationExamples.environment CWE.InitializationExamples.released.state
        CWE.InitializationExamples.rawRequest).snd =
    CWE.InitializationProtocol.Result.created CWE.InitializationExamples.replacementPointer ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
        CWE.InitializationExamples.replacement.state { lifetime := 2, cell := Option.some 0 } =
      Except.ok CWE.InitializationState.uninitialized ∧
    CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
        CWE.InitializationExamples.replacement.state CWE.InitializationExamples.cell =
      Except.error (CWE.InitializationProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.staleLifetime)
) :=
CWE.InitializationExamples.address_reuse_does_not_borrow_old_initialization

theorem initialization_stale_pointer_store_cannot_initialize_replacement : (
(CWE.InitializationProtocol.store
        CWE.InitializationExamples.environment CWE.InitializationExamples.replacement.state
        { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
          value := Option.some 0 }).snd =
    CWE.InitializationProtocol.Result.refused
      (CWE.InitializationProtocol.Failure.heap CWE.TypedResourceProtocol.Failure.staleLifetime) ∧
  CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment
      (CWE.InitializationProtocol.store CWE.InitializationExamples.environment
          CWE.InitializationExamples.replacement.state
          { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
            value := Option.some 0 }).fst
      { lifetime := 2, cell := Option.some 0 } =
    Except.ok CWE.InitializationState.uninitialized
) :=
CWE.InitializationExamples.stale_pointer_store_cannot_initialize_replacement

theorem initialization_explicit_replacement_store_initializes_only_new_lifetime : (
CWE.InitializationProtocol.initializationState
    CWE.InitializationExamples.environment
    (CWE.InitializationProtocol.store CWE.InitializationExamples.environment
        CWE.InitializationExamples.replacement.state
        { pointer := CWE.InitializationExamples.replacementPointer, command := CWE.TypedResourceProtocol.Command.scalar,
          value := Option.some 0 }).fst
    { lifetime := 2, cell := Option.some 0 } =
  Except.ok CWE.InitializationState.initialized
) :=
CWE.InitializationExamples.explicit_replacement_store_initializes_only_new_lifetime

theorem initialization_refused_store_retains_entire_audit_prefix : (
(CWE.InitializationProtocol.store
        CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
        { pointer := CWE.InitializationExamples.pointer, command := CWE.TypedResourceProtocol.Command.scalar,
          value := Option.none }).fst.audit =
  CWE.InitializationExamples.raw.state.audit ++
    [{ occurrence := CWE.InitializationExamples.raw.state.current, lifetime := Option.some 1,
        outcome := CWE.InitializationProtocol.AuditOutcome.refused CWE.InitializationProtocol.Failure.missingValue }]
) :=
CWE.InitializationExamples.refused_store_retains_entire_audit_prefix

theorem initialization_refused_read_retains_entire_audit_prefix : (
(CWE.InitializationProtocol.read
        CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state
        CWE.InitializationExamples.readRequest).fst.audit =
  CWE.InitializationExamples.raw.state.audit ++
    [{ occurrence := CWE.InitializationExamples.raw.state.current, lifetime := Option.some 1,
        outcome :=
          CWE.InitializationProtocol.AuditOutcome.refused CWE.InitializationProtocol.Failure.uninitializedGuard }]
) :=
CWE.InitializationExamples.refused_read_retains_entire_audit_prefix

theorem initialization_complete_repaired_caller_has_real_zero_read : (
(CWE.InitializationProtocol.run
      CWE.InitializationProtocol.checked CWE.InitializationExamples.environment CWE.InitializationProtocol.initial
      CWE.InitializationExamples.validCaller).snd =
  CWE.InitializationProtocol.Result.used CWE.InitializationExamples.zeroUse
) :=
CWE.InitializationExamples.complete_repaired_caller_has_real_zero_read

theorem initialization_complete_repaired_caller_stops_missing_initializer : (
(CWE.InitializationProtocol.run
        CWE.InitializationProtocol.checked CWE.InitializationExamples.environment CWE.InitializationProtocol.initial
        CWE.InitializationExamples.missingCaller).snd =
    CWE.InitializationProtocol.Result.refused CWE.InitializationProtocol.Failure.incorrectInitialization ∧
  (CWE.InitializationProtocol.run CWE.InitializationProtocol.checked CWE.InitializationExamples.environment
          CWE.InitializationProtocol.initial CWE.InitializationExamples.missingCaller).fst.uses =
    []
) :=
CWE.InitializationExamples.complete_repaired_caller_stops_missing_initializer

theorem initialization_complete_unsafe_caller_really_uses_uninitialized_cell : (
(CWE.InitializationProtocol.run
      CWE.InitializationProtocol.unchecked CWE.InitializationExamples.environment CWE.InitializationProtocol.initial
      CWE.InitializationExamples.missingCaller).snd =
  CWE.InitializationProtocol.Result.used
    (let __src := CWE.InitializationExamples.rawUse;
    { occurrence := 2, request := __src.request, index := __src.index, core := __src.core, outcome := __src.outcome })
) :=
CWE.InitializationExamples.complete_unsafe_caller_really_uses_uninitialized_cell

theorem initialization_checked_read_initialized : (
∀ {environment : CWE.InitializationProtocol.Environment}
  {state : CWE.InitializationProtocol.State} {request : CWE.TypedResourceProtocol.AccessRequest}
  {execution : CWE.InitializationProtocol.Use},
  (CWE.InitializationProtocol.read environment state request).snd = CWE.InitializationProtocol.Result.used execution →
    CWE.InitializationProtocol.initializationState environment state
        { lifetime := request.pointer.lifetime,
          cell := Option.some (CWE.InitializationProtocol.commandIndex request.command) } =
      Except.ok CWE.InitializationState.initialized
) :=
CWE.InitializationProtocol.checked_read_initialized

theorem initialization_checked_context_excludes_uninitializedResourceUse : (
∀
  {program : CWE.InitializationProtocol.Program} {environment : CWE.InitializationProtocol.Environment}
  (context : CWE.InitializationProtocol.UseContext program environment),
  program.reading = CWE.TypedResourceProtocol.Mode.checked →
    ∀ (use : CWE.InitializationProtocol.Use), ¬CWE.UseOfUninitializedResource context.model use
) :=
CWE.InitializationProtocol.checked_context_excludes_uninitializedResourceUse

theorem initialization_checked_context_excludes_uninitializedVariableUse : (
∀
  {program : CWE.InitializationProtocol.Program} {environment : CWE.InitializationProtocol.Environment}
  (context : CWE.InitializationProtocol.UseContext program environment),
  program.reading = CWE.TypedResourceProtocol.Mode.checked →
    ∀ (use : CWE.InitializationProtocol.Use), ¬CWE.UseOfUninitializedVariable context.model use
) :=
CWE.InitializationProtocol.checked_context_excludes_uninitializedVariableUse

theorem initialization_checked_initialize_approved : (
∀ {environment : CWE.InitializationProtocol.Environment}
  {state : CWE.InitializationProtocol.State} {request : CWE.InitializationProtocol.InitializerRequest}
  {execution : CWE.InitializationProtocol.Attempt},
  (CWE.InitializationProtocol.initializeResource environment state request).snd =
      CWE.InitializationProtocol.Result.initialized execution →
    CWE.InitializationProtocol.approved environment
        (CWE.InitializationProtocol.initializeResource environment state request).fst
        { lifetime := request.pointer.lifetime, cell := Option.none } =
      Except.ok Bool.true
) :=
CWE.InitializationProtocol.checked_initialize_approved

theorem initialization_checked_context_excludes_incorrectInitialization : (
∀
  {program : CWE.InitializationProtocol.Program} {environment : CWE.InitializationProtocol.Environment}
  (context : CWE.InitializationProtocol.AttemptContext program environment),
  program.initialization = CWE.TypedResourceProtocol.Mode.checked →
    ∀ (attempt : CWE.InitializationProtocol.Attempt), ¬CWE.IncorrectResourceInitialization context.model attempt
) :=
CWE.InitializationProtocol.checked_context_excludes_incorrectInitialization

theorem initialization_checked_run_has_actual_initialized_read : (
∀
  {environment : CWE.InitializationProtocol.Environment} {state : CWE.InitializationProtocol.State}
  {request : CWE.InitializationProtocol.CallerRequest} {execution : CWE.InitializationProtocol.Use},
  (CWE.InitializationProtocol.run CWE.InitializationProtocol.checked environment state request).snd =
      CWE.InitializationProtocol.Result.used execution →
    ∃ before pointer,
      (CWE.InitializationProtocol.read environment before { pointer := pointer, command := request.command }).snd =
          CWE.InitializationProtocol.Result.used execution ∧
        CWE.InitializationProtocol.initializationState environment before
            { lifetime := pointer.lifetime,
              cell := Option.some (CWE.InitializationProtocol.commandIndex request.command) } =
          Except.ok CWE.InitializationState.initialized
) :=
CWE.InitializationProtocol.checked_run_has_actual_initialized_read

theorem case_908_use_before_the_independent_initialization_deadline : (
open CWE CWE.InitializationProtocol CWE.InitializationExamples in
  UseOfUninitializedResource earlyRead.model rawUse ∧ ¬ ImproperInitialization early.model cell 1
) :=
open CWE CWE.InitializationProtocol CWE.InitializationExamples in
  ⟨earlyRead.uninitializedResource_of_knownState (object := lateObject) (resource := resource)
      (settings := lateSpecification) rfl rfl,
   early.before_deadline_excludes_improper (object := lateObject) (resource := resource)
      (settings := lateSpecification) rfl (by decide)⟩

theorem case_1419_incorrect_attempt_precedes_resource_deadline : (
open CWE CWE.InitializationProtocol CWE.InitializationExamples in
  IncorrectResourceInitialization earlyAttempt.model wrongAttempt ∧
    ¬ ImproperInitialization earlyAttempt.post.model earlyAttempt.target earlyAttempt.post.state.current
) :=
open CWE CWE.InitializationProtocol CWE.InitializationExamples in by
  let res := { resource with words := [9] }
  have resolved : resolveTarget environment earlyAttempt.post.state earlyAttempt.target =
      .ok (lateObject, res, lateSpecification) := rfl
  refine ⟨⟨⟨rfl, rfl⟩, earlyAttempt.target, earlyAttempt.post.state.current,
     ⟨rfl, lateObject, res, lateSpecification, resolved, trivial⟩, rfl, rfl, rfl⟩, ?_⟩
  exact earlyAttempt.post.before_deadline_excludes_improper resolved (by decide)

end VulnologyTests.Proofs.Initialization
