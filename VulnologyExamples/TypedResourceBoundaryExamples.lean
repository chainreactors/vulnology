import Vulnology.Mod.TypedResourceConversion
import VulnologyExamples.TypedResourceExamples

namespace CWE.TypedResourceExamples

open TypedResourceProtocol

abbrev releasedState : TypedResourceProtocol.State := (release (wordState .allocation) wordPointer).1
abbrev reusedState : TypedResourceProtocol.State := (initializeResource environment releasedState recordRequest).1
abbrev reusedResource : TypedResourceProtocol.Resource :=
  ⟨2, 100, .structure 7, 2, [7, 9], 2, .initialization, true⟩
abbrev reusedOrigin : OriginRecord := ⟨2, 2, 100, .structure 7, 2, .initialization⟩
abbrev reusedPointer : Pointer := ⟨100, 2, recordView, none⟩
abbrev reusedAccess : AccessRequest := ⟨reusedPointer, .field 0⟩
abbrev reusedExecution : AccessExecution := ⟨3, reusedResource, reusedAccess, .value 7⟩

def reusedContext : AccessContext checked environment where
  trace := [.allocate wordRequest, .release wordPointer, .initialization recordRequest]
  before := reusedState
  reachable := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  original := reusedOrigin
  recorded := by
    change EventRecord.origin reusedOrigin ∈ [.origin (wordOrigin .allocation), .release 1 1, .origin reusedOrigin]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  request := reusedAccess
  execution := reusedExecution
  actual := rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

theorem address_reuse_does_not_reuse_lifetime :
    reusedContext.original.address = (wordOrigin .allocation).address ∧
      reusedContext.original.lifetime ≠ (wordOrigin .allocation).lifetime := ⟨rfl, by decide⟩
theorem old_generation_is_rejected_even_without_type_checks :
    (uncheckedAccess environment reusedState ⟨wordPointer, .scalar⟩).2 = .error .staleLifetime := rfl
theorem new_generation_really_has_an_actual_access :
    (access environment reusedState reusedAccess).2 = .accessed reusedExecution := rfl
theorem old_allocation_is_not_the_new_typed_origin :
    ¬ reusedContext.model.origin 1 0 .allocation .scalar := by
  intro origin
  have impossible : (1 : Nat) = 2 := origin.1
  cases impossible
theorem reuse_with_valid_new_view_is_not_type_confusion :
    ¬ IncompatibleTypedResourceAccess reusedContext.model 2 reusedExecution :=
  checked_context_excludes_typeConfusion reusedContext 2 reusedExecution
theorem old_origin_cannot_explain_new_object_access :
    ¬ IncompatibleTypedResourceAccess reusedContext.model 0 reusedExecution := by
  rintro ⟨_, _, _, _, _, _, origin, _⟩
  have impossible : (0 : Nat) = 2 := origin.2.1
  cases impossible

abbrev eraseCast : CastRequest := ⟨recordPointer, ⟨.opaque, none⟩, .inspect⟩
abbrev opaquePointer : Pointer := ⟨100, 1, ⟨.opaque, none⟩, some 1⟩
abbrev eraseExecution : CastExecution := ⟨1, recordResource, eraseCast, opaquePointer⟩
abbrev erasedState : TypedResourceProtocol.State := (cast environment recordState eraseCast).1
abbrev revealCast : CastRequest := ⟨opaquePointer, recordView, .use (.field 0)⟩
abbrev revealedPointer : Pointer := ⟨100, 1, recordView, some 2⟩
abbrev revealExecution : CastExecution := ⟨2, recordResource, revealCast, revealedPointer⟩
abbrev revealedState : TypedResourceProtocol.State := (cast environment erasedState revealCast).1
abbrev revealedAccess : AccessRequest := ⟨revealedPointer, .field 0⟩
abbrev revealedExecution : AccessExecution := ⟨3, recordResource, revealedAccess, .value 7⟩

def revealedContext : AccessContext checked environment where
  trace := [.initialization recordRequest, .cast eraseCast, .cast revealCast]
  before := revealedState
  reachable := .cons rfl (.cons rfl (.cons rfl (.nil _)))
  original := recordOrigin
  recorded := by
    change EventRecord.origin recordOrigin ∈ [.origin recordOrigin, .cast eraseExecution, .cast revealExecution]
    exact List.mem_cons_self
  request := revealedAccess
  execution := revealedExecution
  actual := rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

theorem actual_structure_can_be_recovered_from_a_void_view :
    revealCast.pointer.view.type = .opaque ∧
      (access environment revealedState revealedAccess).2 = .accessed revealedExecution := ⟨rfl, rfl⟩
theorem void_view_does_not_make_structure_a_nonstructure_target :
    ¬ NonstructurePointerFieldAccess revealedContext.pointerModel 0 revealExecution revealedExecution := by
  rintro ⟨_, _, originalType, _, _, _, _, _, _, origin, nonstructure, _⟩
  have original : originalType = TypeTag.structure 7 := origin.2.2.2
  have scalar : originalType = TypeTag.scalar := nonstructure
  have impossible := scalar.symm.trans original
  cases impossible

theorem unknown_rule_configuration_is_not_incompatibility :
    (uncheckedAccess { environment with rules := none } (badCastState .allocation) badAccess).2 =
      .error .unknownRules := rfl
theorem unknown_layout_configuration_is_not_a_default :
    (allocate { environment with layouts := none } initial wordRequest).2 = .error .unknownLayouts := rfl
theorem absent_layout_record_is_explicit_error :
    (allocate environment initial { wordRequest with layout := 99 }).2 = .error .unknownLayout := rfl
theorem missing_payload_is_not_zero_initialized :
    (allocate environment initial { wordRequest with words := [] }).2 = .error .invalidPayload := rfl
theorem live_address_cannot_be_silently_retyped :
    (initializeResource environment (wordState .allocation) recordRequest).2 = .error .addressInUse := rfl
theorem absent_target_does_not_create_a_resource :
    (access environment initial ⟨wordPointer, .scalar⟩).2 = .error .unknownTarget := rfl
theorem released_instance_is_an_explicit_error :
    (uncheckedAccess environment releasedState ⟨wordPointer, .scalar⟩).2 = .error .released := rfl
theorem nonexisting_field_is_not_an_invented_value :
    (uncheckedAccess environment differentTypeState ⟨differentTypePointer, .field 99⟩).2 = .error .invalidField := rfl
theorem unknown_cast_origin_is_not_an_actual_cast :
    (uncheckedAccess environment recordState ⟨⟨100, 1, recordView, some 999⟩, .field 0⟩).2 =
      .error .invalidCastOrigin := rfl
theorem explicit_void_view_cannot_be_dereferenced :
    (uncheckedAccess environment erasedState ⟨opaquePointer, .scalar⟩).2 = .error .notDereferenceable := rfl

theorem error_audit_preserves_prefix (history : List Audit) :
    (access environment { initial with audit := history } ⟨wordPointer, .scalar⟩).1.audit =
      history ++ [⟨0, some 1, .error .unknownTarget⟩] := rfl
theorem configuration_error_audit_preserves_prefix (history : List Audit) :
    (allocate { environment with layouts := none } { initial with audit := history } wordRequest).1.audit =
      history ++ [⟨0, none, .error .unknownLayouts⟩] := rfl
theorem failed_access_does_not_append_a_fake_access_event :
    (access environment initial ⟨wordPointer, .scalar⟩).1.events = [] := rfl
theorem actual_undefined_access_retains_precise_audit :
    (uncheckedAccess environment (badCastState .allocation) badAccess).1.audit =
      [⟨0, some 1, .originated⟩, ⟨1, some 1, .casted⟩, ⟨2, some 1, .undefinedAccess⟩] := rfl


/-- This is the explicit bridge: source lifetime, returned lifetime, actual
result-to-access edge and the SAME approved conversion contract are proved. -/
theorem incompatible_access_lifts_only_with_bound_actual_conversion :
    IncorrectTypeConversion (badConversionContext .allocation).conversion () := by
  apply incompatibleViewAccess_with_bound_conversion_implies_incorrectTypeConversion
    (conversion := (badConversionContext .allocation).conversion) (request := ())
    conversionUse (nonstructure_actual_access .allocation) trivial
    (by change wordView ≠ oneFieldView; decide)
    (result := uncheckedCast environment (wordState .allocation) badCast)
    ⟨rfl, rfl, rfl, rfl⟩
  · intro lifetime kind originalType accessedType current origin used
    exact ⟨origin.1.symm, by cases used.1; exact congrArg some used.2.1.symm,
      ⟨badCastExecution .allocation, rfl, rfl, rfl, rfl⟩⟩
  · intro lifetime kind originalType accessedType current origin used _ _ edge correct
    rcases used with ⟨_, _, _, sameAccessed⟩
    exact ⟨origin.2.2.2, sameAccessed,
      (badConversionContext .allocation).approved_fed_access_compatible edge correct⟩

end CWE.TypedResourceExamples
