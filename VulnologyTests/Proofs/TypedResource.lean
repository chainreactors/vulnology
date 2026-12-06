import Vulnology.Mod.TypedResource

namespace VulnologyTests.Proofs.TypedResource

theorem type_conversion_nonstructure_actual_access : (
∀ (kind : CWE.TypedResourceOriginKind),
  CWE.IncompatibleTypedResourceAccess (CWE.TypedResourceExamples.badContext kind).model 0
    (CWE.TypedResourceExamples.badAccessExecution kind)
) :=
CWE.TypedResourceExamples.nonstructure_actual_access

theorem type_conversion_allocation_alone_supplies_origin : (
CWE.IncompatibleTypedResourceAccess
  (CWE.TypedResourceExamples.badContext CWE.TypedResourceOriginKind.allocation).model 0
  (CWE.TypedResourceExamples.badAccessExecution CWE.TypedResourceOriginKind.allocation)
) :=
CWE.TypedResourceExamples.allocation_alone_supplies_origin

theorem type_conversion_initialization_without_malloc_supplies_origin : (
CWE.IncompatibleTypedResourceAccess
  (CWE.TypedResourceExamples.badContext CWE.TypedResourceOriginKind.initialization).model 0
  (CWE.TypedResourceExamples.badAccessExecution CWE.TypedResourceOriginKind.initialization)
) :=
CWE.TypedResourceExamples.initialization_without_malloc_supplies_origin

theorem type_conversion_nonstructure_pointer_field_access : (
∀ (kind : CWE.TypedResourceOriginKind),
  CWE.NonstructurePointerFieldAccess (CWE.TypedResourceExamples.badContext kind).pointerModel 0
    (CWE.TypedResourceExamples.badCastExecution kind) (CWE.TypedResourceExamples.badAccessExecution kind)
) :=
CWE.TypedResourceExamples.nonstructure_pointer_field_access

theorem type_conversion_nonstructure_cast_violates_full_conversion_contract : (
∀
  (kind : CWE.TypedResourceOriginKind),
  CWE.IncorrectTypeConversion (CWE.TypedResourceExamples.badConversionContext kind).conversion ()
) :=
CWE.TypedResourceExamples.nonstructure_cast_violates_full_conversion_contract

theorem type_conversion_no_invented_value_after_incompatible_access : (
∀ (kind : CWE.TypedResourceOriginKind),
  (CWE.TypedResourceExamples.badAccessExecution kind).outcome = CWE.TypedResourceProtocol.ReadOutcome.undefined
) :=
CWE.TypedResourceExamples.no_invented_value_after_incompatible_access

theorem type_conversion_actual_undefined_is_not_an_error : (
∀ (kind : CWE.TypedResourceOriginKind),
  (CWE.TypedResourceProtocol.uncheckedAccess CWE.TypedResourceExamples.environment
        (CWE.TypedResourceExamples.badCastState kind) CWE.TypedResourceExamples.badAccess).snd =
    CWE.TypedResourceProtocol.Result.accessed (CWE.TypedResourceExamples.badAccessExecution kind)
) :=
CWE.TypedResourceExamples.actual_undefined_is_not_an_error

theorem type_conversion_checked_cast_rejects_incompatible_intended_use : (
∀ (kind : CWE.TypedResourceOriginKind),
  (CWE.TypedResourceProtocol.cast CWE.TypedResourceExamples.environment (CWE.TypedResourceExamples.wordState kind)
        CWE.TypedResourceExamples.badCast).snd =
    CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.incompatibleType
) :=
CWE.TypedResourceExamples.checked_cast_rejects_incompatible_intended_use

theorem type_conversion_checked_access_rejects_bad_view_even_after_actual_cast : (
∀
  (kind : CWE.TypedResourceOriginKind),
  (CWE.TypedResourceProtocol.access CWE.TypedResourceExamples.environment (CWE.TypedResourceExamples.badCastState kind)
        CWE.TypedResourceExamples.badAccess).snd =
    CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.incompatibleType
) :=
CWE.TypedResourceExamples.checked_access_rejects_bad_view_even_after_actual_cast

theorem type_conversion_a_cast_is_not_an_access : (
∀ (kind : CWE.TypedResourceOriginKind)
  (execution : CWE.TypedResourceProtocol.AccessExecution),
  (CWE.TypedResourceProtocol.uncheckedCast CWE.TypedResourceExamples.environment
        (CWE.TypedResourceExamples.wordState kind) CWE.TypedResourceExamples.badCast).snd ≠
    CWE.TypedResourceProtocol.Result.accessed execution
) :=
CWE.TypedResourceExamples.a_cast_is_not_an_access

theorem type_conversion_distinct_types_can_have_compatible_actual_access : (
CWE.TypedResourceExamples.compatibleContext.original.type ≠
    CWE.TypedResourceExamples.compatibleContext.execution.request.pointer.view.type ∧
  (CWE.TypedResourceProtocol.access CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.differentTypeState
        CWE.TypedResourceExamples.differentTypeAccess).snd =
    CWE.TypedResourceProtocol.Result.accessed CWE.TypedResourceExamples.differentTypeExecution
) :=
CWE.TypedResourceExamples.distinct_types_can_have_compatible_actual_access

theorem type_conversion_compatible_actual_access_is_not_type_confusion : (
¬CWE.IncompatibleTypedResourceAccess
    CWE.TypedResourceExamples.compatibleContext.model 0 CWE.TypedResourceExamples.differentTypeExecution
) :=
CWE.TypedResourceExamples.compatible_actual_access_is_not_type_confusion

theorem type_conversion_compatible_conversion_has_correct_actual_result : (
¬CWE.IncorrectTypeConversion
    CWE.TypedResourceExamples.compatibleConversionContext.conversion ()
) :=
CWE.TypedResourceExamples.compatible_conversion_has_correct_actual_result

theorem type_conversion_same_nominal_type_can_have_incompatible_access : (
CWE.IncompatibleTypedResourceAccess
  CWE.TypedResourceExamples.sameNameContext.model 0 CWE.TypedResourceExamples.sameNameExecution
) :=
CWE.TypedResourceExamples.same_nominal_type_can_have_incompatible_access

theorem type_conversion_same_nominal_type_is_really_equal : (
CWE.TypedResourceExamples.sameNameContext.original.type =
  CWE.TypedResourceExamples.sameNameContext.execution.request.pointer.view.type
) :=
CWE.TypedResourceExamples.same_nominal_type_is_really_equal

theorem type_conversion_unknown_pointer_is_explicit_error : (
∀ (history : List CWE.TypedResourceProtocol.Failure),
  CWE.TypedResourceProtocol.observePointer Option.none history =
    (Except.error CWE.TypedResourceProtocol.Failure.unknownPointer,
      history ++ [CWE.TypedResourceProtocol.Failure.unknownPointer])
) :=
CWE.TypedResourceExamples.unknown_pointer_is_explicit_error

theorem type_conversion_unknown_type_is_not_an_opaque_pointer : (
∀
  (history : List CWE.TypedResourceProtocol.Failure),
  CWE.TypedResourceProtocol.observePointer
      (Option.some { address := 100, lifetime := 1, type := Option.none, layout := Option.none, cast := Option.none })
      history =
    (Except.error CWE.TypedResourceProtocol.Failure.unknownType,
      history ++ [CWE.TypedResourceProtocol.Failure.unknownType])
) :=
CWE.TypedResourceExamples.unknown_type_is_not_an_opaque_pointer

theorem type_conversion_unknown_layout_is_not_a_default_layout : (
∀
  (history : List CWE.TypedResourceProtocol.Failure),
  CWE.TypedResourceProtocol.observePointer
      (Option.some
        { address := 100, lifetime := 1, type := Option.some (CWE.TypedResourceProtocol.TypeTag.structure 7),
          layout := Option.none, cast := Option.none })
      history =
    (Except.error CWE.TypedResourceProtocol.Failure.unknownLayout,
      history ++ [CWE.TypedResourceProtocol.Failure.unknownLayout])
) :=
CWE.TypedResourceExamples.unknown_layout_is_not_a_default_layout

theorem type_conversion_explicit_opaque_pointer_is_known : (
∀ (history : List CWE.TypedResourceProtocol.Failure),
  CWE.TypedResourceProtocol.observePointer
      (Option.some
        { address := 100, lifetime := 1, type := Option.some CWE.TypedResourceProtocol.TypeTag.opaque,
          layout := Option.none, cast := Option.none })
      history =
    (Except.ok
        { address := 100, lifetime := 1,
          view := { type := CWE.TypedResourceProtocol.TypeTag.opaque, layout := Option.none }, cast := Option.none },
      history)
) :=
CWE.TypedResourceExamples.explicit_opaque_pointer_is_known

theorem type_conversion_missing_outcome_is_not_undefined : (
∀ (history : List CWE.TypedResourceProtocol.Failure),
  (CWE.TypedResourceExamples.badContext CWE.TypedResourceOriginKind.allocation).observeOutcome Option.none history =
    (Except.error CWE.TypedResourceProtocol.Failure.unknownOutcome,
      history ++ [CWE.TypedResourceProtocol.Failure.unknownOutcome])
) :=
CWE.TypedResourceExamples.missing_outcome_is_not_undefined

theorem type_conversion_actual_undefined_observation_is_known : (
∀
  (history : List CWE.TypedResourceProtocol.Failure),
  (CWE.TypedResourceExamples.badContext CWE.TypedResourceOriginKind.allocation).observeOutcome
      (Option.some CWE.TypedResourceProtocol.ReadOutcome.undefined) history =
    (Except.ok CWE.TypedResourceProtocol.ReadOutcome.undefined, history)
) :=
CWE.TypedResourceExamples.actual_undefined_observation_is_known

theorem type_conversion_wrong_observed_value_is_retained_error : (
∀
  (history : List CWE.TypedResourceProtocol.Failure),
  CWE.TypedResourceExamples.compatibleContext.observeOutcome
      (Option.some (CWE.TypedResourceProtocol.ReadOutcome.value 0)) history =
    (Except.error CWE.TypedResourceProtocol.Failure.inconsistentOutcome,
      history ++ [CWE.TypedResourceProtocol.Failure.inconsistentOutcome])
) :=
CWE.TypedResourceExamples.wrong_observed_value_is_retained_error

theorem type_conversion_address_reuse_does_not_reuse_lifetime : (
CWE.TypedResourceExamples.reusedContext.original.address =
    (CWE.TypedResourceExamples.wordOrigin CWE.TypedResourceOriginKind.allocation).address ∧
  CWE.TypedResourceExamples.reusedContext.original.lifetime ≠
    (CWE.TypedResourceExamples.wordOrigin CWE.TypedResourceOriginKind.allocation).lifetime
) :=
CWE.TypedResourceExamples.address_reuse_does_not_reuse_lifetime

theorem type_conversion_old_generation_is_rejected_even_without_type_checks : (
(CWE.TypedResourceProtocol.uncheckedAccess
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.reusedState
      { pointer := CWE.TypedResourceExamples.wordPointer, command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.staleLifetime
) :=
CWE.TypedResourceExamples.old_generation_is_rejected_even_without_type_checks

theorem type_conversion_new_generation_really_has_an_actual_access : (
(CWE.TypedResourceProtocol.access
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.reusedState
      CWE.TypedResourceExamples.reusedAccess).snd =
  CWE.TypedResourceProtocol.Result.accessed CWE.TypedResourceExamples.reusedExecution
) :=
CWE.TypedResourceExamples.new_generation_really_has_an_actual_access

theorem type_conversion_old_allocation_is_not_the_new_typed_origin : (
¬CWE.TypedResourceExamples.reusedContext.model.origin
    1 0 CWE.TypedResourceOriginKind.allocation CWE.TypedResourceProtocol.TypeTag.scalar
) :=
CWE.TypedResourceExamples.old_allocation_is_not_the_new_typed_origin

theorem type_conversion_reuse_with_valid_new_view_is_not_type_confusion : (
¬CWE.IncompatibleTypedResourceAccess
    CWE.TypedResourceExamples.reusedContext.model 2 CWE.TypedResourceExamples.reusedExecution
) :=
CWE.TypedResourceExamples.reuse_with_valid_new_view_is_not_type_confusion

theorem type_conversion_old_origin_cannot_explain_new_object_access : (
¬CWE.IncompatibleTypedResourceAccess
    CWE.TypedResourceExamples.reusedContext.model 0 CWE.TypedResourceExamples.reusedExecution
) :=
CWE.TypedResourceExamples.old_origin_cannot_explain_new_object_access

theorem type_conversion_actual_structure_can_be_recovered_from_a_void_view : (
CWE.TypedResourceExamples.revealCast.pointer.view.type =
    CWE.TypedResourceProtocol.TypeTag.opaque ∧
  (CWE.TypedResourceProtocol.access CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.revealedState
        CWE.TypedResourceExamples.revealedAccess).snd =
    CWE.TypedResourceProtocol.Result.accessed CWE.TypedResourceExamples.revealedExecution
) :=
CWE.TypedResourceExamples.actual_structure_can_be_recovered_from_a_void_view

theorem type_conversion_void_view_does_not_make_structure_a_nonstructure_target : (
¬CWE.NonstructurePointerFieldAccess
    CWE.TypedResourceExamples.revealedContext.pointerModel 0 CWE.TypedResourceExamples.revealExecution
    CWE.TypedResourceExamples.revealedExecution
) :=
CWE.TypedResourceExamples.void_view_does_not_make_structure_a_nonstructure_target

theorem type_conversion_unknown_rule_configuration_is_not_incompatibility : (
(CWE.TypedResourceProtocol.uncheckedAccess
      (let __src := CWE.TypedResourceExamples.environment;
      { layouts := __src.layouts, rules := Option.none })
      (CWE.TypedResourceExamples.badCastState CWE.TypedResourceOriginKind.allocation)
      CWE.TypedResourceExamples.badAccess).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.unknownRules
) :=
CWE.TypedResourceExamples.unknown_rule_configuration_is_not_incompatibility

theorem type_conversion_unknown_layout_configuration_is_not_a_default : (
(CWE.TypedResourceProtocol.allocate
      (let __src := CWE.TypedResourceExamples.environment;
      { layouts := Option.none, rules := __src.rules })
      CWE.TypedResourceProtocol.initial CWE.TypedResourceExamples.wordRequest).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.unknownLayouts
) :=
CWE.TypedResourceExamples.unknown_layout_configuration_is_not_a_default

theorem type_conversion_absent_layout_record_is_explicit_error : (
(CWE.TypedResourceProtocol.allocate
      CWE.TypedResourceExamples.environment CWE.TypedResourceProtocol.initial
      (let __src := CWE.TypedResourceExamples.wordRequest;
      { address := __src.address, type := __src.type, layout := 99, words := __src.words })).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.unknownLayout
) :=
CWE.TypedResourceExamples.absent_layout_record_is_explicit_error

theorem type_conversion_missing_payload_is_not_zero_initialized : (
(CWE.TypedResourceProtocol.allocate
      CWE.TypedResourceExamples.environment CWE.TypedResourceProtocol.initial
      (let __src := CWE.TypedResourceExamples.wordRequest;
      { address := __src.address, type := __src.type, layout := __src.layout, words := [] })).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.invalidPayload
) :=
CWE.TypedResourceExamples.missing_payload_is_not_zero_initialized

theorem type_conversion_live_address_cannot_be_silently_retyped : (
(CWE.TypedResourceProtocol.initializeResource
      CWE.TypedResourceExamples.environment (CWE.TypedResourceExamples.wordState CWE.TypedResourceOriginKind.allocation)
      CWE.TypedResourceExamples.recordRequest).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.addressInUse
) :=
CWE.TypedResourceExamples.live_address_cannot_be_silently_retyped

theorem type_conversion_absent_target_does_not_create_a_resource : (
(CWE.TypedResourceProtocol.access
      CWE.TypedResourceExamples.environment CWE.TypedResourceProtocol.initial
      { pointer := CWE.TypedResourceExamples.wordPointer, command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.unknownTarget
) :=
CWE.TypedResourceExamples.absent_target_does_not_create_a_resource

theorem type_conversion_released_instance_is_an_explicit_error : (
(CWE.TypedResourceProtocol.uncheckedAccess
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.releasedState
      { pointer := CWE.TypedResourceExamples.wordPointer, command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.released
) :=
CWE.TypedResourceExamples.released_instance_is_an_explicit_error

theorem type_conversion_nonexisting_field_is_not_an_invented_value : (
(CWE.TypedResourceProtocol.uncheckedAccess
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.differentTypeState
      { pointer := CWE.TypedResourceExamples.differentTypePointer,
        command := CWE.TypedResourceProtocol.Command.field 99 }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.invalidField
) :=
CWE.TypedResourceExamples.nonexisting_field_is_not_an_invented_value

theorem type_conversion_unknown_cast_origin_is_not_an_actual_cast : (
(CWE.TypedResourceProtocol.uncheckedAccess
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.recordState
      {
        pointer :=
          { address := 100, lifetime := 1, view := CWE.TypedResourceExamples.recordView, cast := Option.some 999 },
        command := CWE.TypedResourceProtocol.Command.field 0 }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.invalidCastOrigin
) :=
CWE.TypedResourceExamples.unknown_cast_origin_is_not_an_actual_cast

theorem type_conversion_explicit_void_view_cannot_be_dereferenced : (
(CWE.TypedResourceProtocol.uncheckedAccess
      CWE.TypedResourceExamples.environment CWE.TypedResourceExamples.erasedState
      { pointer := CWE.TypedResourceExamples.opaquePointer, command := CWE.TypedResourceProtocol.Command.scalar }).snd =
  CWE.TypedResourceProtocol.Result.error CWE.TypedResourceProtocol.Failure.notDereferenceable
) :=
CWE.TypedResourceExamples.explicit_void_view_cannot_be_dereferenced

theorem type_conversion_error_audit_preserves_prefix : (
∀ (history : List CWE.TypedResourceProtocol.Audit),
  (CWE.TypedResourceProtocol.access CWE.TypedResourceExamples.environment
          (let __src := CWE.TypedResourceProtocol.initial;
          { nextLifetime := __src.nextLifetime, nextOccurrence := __src.nextOccurrence, resources := __src.resources,
            events := __src.events, audit := history })
          { pointer := CWE.TypedResourceExamples.wordPointer,
            command := CWE.TypedResourceProtocol.Command.scalar }).fst.audit =
    history ++
      [{ occurrence := 0, lifetime := Option.some 1,
          outcome := CWE.TypedResourceProtocol.AuditOutcome.error CWE.TypedResourceProtocol.Failure.unknownTarget }]
) :=
CWE.TypedResourceExamples.error_audit_preserves_prefix

theorem type_conversion_configuration_error_audit_preserves_prefix : (
∀
  (history : List CWE.TypedResourceProtocol.Audit),
  (CWE.TypedResourceProtocol.allocate
          (let __src := CWE.TypedResourceExamples.environment;
          { layouts := Option.none, rules := __src.rules })
          (let __src := CWE.TypedResourceProtocol.initial;
          { nextLifetime := __src.nextLifetime, nextOccurrence := __src.nextOccurrence, resources := __src.resources,
            events := __src.events, audit := history })
          CWE.TypedResourceExamples.wordRequest).fst.audit =
    history ++
      [{ occurrence := 0, lifetime := Option.none,
          outcome := CWE.TypedResourceProtocol.AuditOutcome.error CWE.TypedResourceProtocol.Failure.unknownLayouts }]
) :=
CWE.TypedResourceExamples.configuration_error_audit_preserves_prefix

theorem type_conversion_failed_access_does_not_append_a_fake_access_event : (
(CWE.TypedResourceProtocol.access
        CWE.TypedResourceExamples.environment CWE.TypedResourceProtocol.initial
        { pointer := CWE.TypedResourceExamples.wordPointer,
          command := CWE.TypedResourceProtocol.Command.scalar }).fst.events =
  []
) :=
CWE.TypedResourceExamples.failed_access_does_not_append_a_fake_access_event

theorem type_conversion_actual_undefined_access_retains_precise_audit : (
(CWE.TypedResourceProtocol.uncheckedAccess
        CWE.TypedResourceExamples.environment
        (CWE.TypedResourceExamples.badCastState CWE.TypedResourceOriginKind.allocation)
        CWE.TypedResourceExamples.badAccess).fst.audit =
  [{ occurrence := 0, lifetime := Option.some 1, outcome := CWE.TypedResourceProtocol.AuditOutcome.originated },
    { occurrence := 1, lifetime := Option.some 1, outcome := CWE.TypedResourceProtocol.AuditOutcome.casted },
    { occurrence := 2, lifetime := Option.some 1, outcome := CWE.TypedResourceProtocol.AuditOutcome.undefinedAccess }]
) :=
CWE.TypedResourceExamples.actual_undefined_access_retains_precise_audit

theorem type_conversion_incompatible_access_lifts_only_with_bound_actual_conversion : (
CWE.IncorrectTypeConversion
  (CWE.TypedResourceExamples.badConversionContext CWE.TypedResourceOriginKind.allocation).conversion ()
) :=
CWE.TypedResourceExamples.incompatible_access_lifts_only_with_bound_actual_conversion

theorem type_conversion_checked_cast_intended_use_compatible : (
∀
  {environment : CWE.TypedResourceProtocol.Environment} {state : CWE.TypedResourceProtocol.State}
  {request : CWE.TypedResourceProtocol.CastRequest} {execution : CWE.TypedResourceProtocol.CastExecution}
  {command : CWE.TypedResourceProtocol.Command},
  (CWE.TypedResourceProtocol.cast environment state request).snd = CWE.TypedResourceProtocol.Result.casted execution →
    request.intent = CWE.TypedResourceProtocol.Intent.use command →
      CWE.TypedResourceProtocol.compatibility environment execution.resource execution.pointer.view command =
        Except.ok Bool.true
) :=
CWE.TypedResourceProtocol.checked_cast_intended_use_compatible

theorem type_conversion_checked_access_compatible : (
∀ {environment : CWE.TypedResourceProtocol.Environment}
  {state : CWE.TypedResourceProtocol.State} {request : CWE.TypedResourceProtocol.AccessRequest}
  {execution : CWE.TypedResourceProtocol.AccessExecution},
  (CWE.TypedResourceProtocol.access environment state request).snd =
      CWE.TypedResourceProtocol.Result.accessed execution →
    CWE.TypedResourceProtocol.compatibility environment execution.resource execution.request.pointer.view
        execution.request.command =
      Except.ok Bool.true
) :=
CWE.TypedResourceProtocol.checked_access_compatible

theorem type_conversion_checked_access_context_excludes_typeConfusion : (
∀
  {program : CWE.TypedResourceProtocol.Program} {environment : CWE.TypedResourceProtocol.Environment}
  (context : CWE.TypedResourceProtocol.AccessContext program environment),
  program.accessMode = CWE.TypedResourceProtocol.Mode.checked →
    ∀ (original : Nat) (access : CWE.TypedResourceProtocol.AccessExecution),
      ¬CWE.IncompatibleTypedResourceAccess context.model original access
) :=
CWE.TypedResourceProtocol.checked_access_context_excludes_typeConfusion

theorem type_conversion_checked_context_excludes_typeConfusion : (
∀
  {environment : CWE.TypedResourceProtocol.Environment}
  (context : CWE.TypedResourceProtocol.AccessContext CWE.TypedResourceProtocol.checked environment) (original : Nat)
  (access : CWE.TypedResourceProtocol.AccessExecution),
  ¬CWE.IncompatibleTypedResourceAccess context.model original access
) :=
CWE.TypedResourceProtocol.checked_context_excludes_typeConfusion

theorem type_conversion_checked_cast_context_excludes_incorrectConversion : (
∀
  {environment : CWE.TypedResourceProtocol.Environment}
  (context : CWE.TypedResourceProtocol.CastContext CWE.TypedResourceProtocol.checked environment),
  ¬CWE.IncorrectTypeConversion context.conversion ()
) :=
CWE.TypedResourceProtocol.checked_cast_context_excludes_incorrectConversion

theorem type_conversion_cast_with_rejected_reference_is_incorrectConversion : (
∀
  {program : CWE.TypedResourceProtocol.Program} {environment : CWE.TypedResourceProtocol.Environment}
  {reason : CWE.TypedResourceProtocol.Failure} (context : CWE.TypedResourceProtocol.CastContext program environment),
  context.request.pointer.view ≠ context.request.target →
    (CWE.TypedResourceProtocol.cast environment context.before context.request).snd =
        CWE.TypedResourceProtocol.Result.error reason →
      CWE.IncorrectTypeConversion context.conversion ()
) :=
CWE.TypedResourceProtocol.cast_with_rejected_reference_is_incorrectConversion

end VulnologyTests.Proofs.TypedResource
