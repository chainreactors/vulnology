import Vulnology.Mod.TypedResourceConversion

namespace CWE.TypedResourceExamples

open TypedResourceProtocol

abbrev environment : Environment := ⟨
  some [⟨1, .scalar, 1, 1⟩, ⟨2, .structure, 2, 1⟩,
        ⟨3, .structure, 3, 1⟩, ⟨4, .structure, 1, 1⟩],
  some [⟨.scalar, 1, .scalar, 1, .scalar⟩,
        ⟨.structure 7, 2, .structure 7, 2, .field 0⟩,
        ⟨.structure 7, 2, .structure 7, 2, .field 1⟩,
        ⟨.structure 7, 2, .scalar, 1, .scalar⟩]⟩

abbrev wordView : View := ⟨.scalar, some 1⟩
abbrev recordView : View := ⟨.structure 7, some 2⟩
abbrev incompatibleRecordView : View := ⟨.structure 7, some 3⟩
abbrev oneFieldView : View := ⟨.structure 7, some 4⟩
abbrev wordRequest : OriginRequest := ⟨100, .scalar, 1, [42]⟩
abbrev recordRequest : OriginRequest := ⟨100, .structure 7, 2, [7, 9]⟩

def originEvent : TypedResourceOriginKind → Event
  | .allocation => .allocate wordRequest
  | .initialization => .initialization wordRequest

abbrev wordResource (kind : TypedResourceOriginKind) : TypedResourceProtocol.Resource :=
  ⟨1, 100, .scalar, 1, [42], 0, kind, true⟩
abbrev wordOrigin (kind : TypedResourceOriginKind) : OriginRecord := ⟨0, 1, 100, .scalar, 1, kind⟩
abbrev wordPointer : Pointer := ⟨100, 1, wordView, none⟩
abbrev wordState (kind : TypedResourceOriginKind) : TypedResourceProtocol.State :=
  (originate environment kind initial wordRequest).1
abbrev badCast : CastRequest := ⟨wordPointer, oneFieldView, .use (.field 0)⟩
abbrev badPointer : Pointer := ⟨100, 1, oneFieldView, some 1⟩
abbrev badCastExecution (kind : TypedResourceOriginKind) : CastExecution :=
  ⟨1, wordResource kind, badCast, badPointer⟩
abbrev badCastState (kind : TypedResourceOriginKind) : TypedResourceProtocol.State :=
  (uncheckedCast environment (wordState kind) badCast).1
abbrev badAccess : AccessRequest := ⟨badPointer, .field 0⟩
abbrev badAccessExecution (kind : TypedResourceOriginKind) : AccessExecution :=
  ⟨2, wordResource kind, badAccess, .undefined⟩

def badContext (kind : TypedResourceOriginKind) : AccessContext unchecked environment where
  trace := [originEvent kind, .cast badCast]
  before := badCastState kind
  reachable := by cases kind <;> exact .cons rfl (.cons rfl (.nil _))
  original := wordOrigin kind
  recorded := by cases kind <;> exact List.mem_cons_self
  request := badAccess
  execution := badAccessExecution kind
  actual := by cases kind <;> rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

def badConversionContext (kind : TypedResourceOriginKind) : CastContext unchecked environment where
  trace := [originEvent kind]
  before := wordState kind
  reachable := by cases kind <;> exact .cons rfl (.nil _)
  original := wordOrigin kind
  recorded := by
    change EventRecord.origin (wordOrigin kind) ∈ [.origin (wordOrigin kind)]
    exact List.mem_cons_self
  request := badCast
  execution := badCastExecution kind
  actual := by cases kind <;> rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

theorem nonstructure_actual_access (kind : TypedResourceOriginKind) :
    IncompatibleTypedResourceAccess (badContext kind).model 0 (badAccessExecution kind) := by
  refine ⟨1, kind, .scalar, .structure 7, 2, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    (by change (0 : Nat) < 2; decide), ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro compatible
  cases kind
  · have impossible : (Except.ok false : Except Failure Bool) = .ok true := compatible.2.2
    cases impossible
  · have impossible : (Except.ok false : Except Failure Bool) = .ok true := compatible.2.2
    cases impossible

theorem allocation_alone_supplies_origin :
    IncompatibleTypedResourceAccess (badContext .allocation).model 0 (badAccessExecution .allocation) :=
  nonstructure_actual_access .allocation

theorem initialization_without_malloc_supplies_origin :
    IncompatibleTypedResourceAccess (badContext .initialization).model 0 (badAccessExecution .initialization) :=
  nonstructure_actual_access .initialization

theorem nonstructure_pointer_field_access (kind : TypedResourceOriginKind) :
    NonstructurePointerFieldAccess (badContext kind).pointerModel 0 (badCastExecution kind) (badAccessExecution kind) := by
  refine ⟨1, kind, .scalar, .structure 7, 1, 2, badPointer, 0,
    rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨7, rfl⟩,
    (by change (0 : Nat) < 1; decide), (by change (1 : Nat) < 2; decide), ?_,
    ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  cases kind <;> exact List.mem_cons_of_mem _ List.mem_cons_self

theorem nonstructure_cast_violates_full_conversion_contract (kind : TypedResourceOriginKind) :
    IncorrectTypeConversion (badConversionContext kind).conversion () := by
  cases kind
  · exact cast_with_rejected_reference_is_incorrectConversion (badConversionContext .allocation)
      (by change wordView ≠ oneFieldView; decide) rfl
  · exact cast_with_rejected_reference_is_incorrectConversion (badConversionContext .initialization)
      (by change wordView ≠ oneFieldView; decide) rfl

theorem no_invented_value_after_incompatible_access (kind : TypedResourceOriginKind) :
    (badAccessExecution kind).outcome = .undefined := rfl
theorem actual_undefined_is_not_an_error (kind : TypedResourceOriginKind) :
    (uncheckedAccess environment (badCastState kind) badAccess).2 = .accessed (badAccessExecution kind) := by cases kind <;> rfl
theorem checked_cast_rejects_incompatible_intended_use (kind : TypedResourceOriginKind) :
    (cast environment (wordState kind) badCast).2 = .error .incompatibleType := by cases kind <;> rfl
theorem checked_access_rejects_bad_view_even_after_actual_cast (kind : TypedResourceOriginKind) :
    (access environment (badCastState kind) badAccess).2 = .error .incompatibleType := by cases kind <;> rfl

theorem a_cast_is_not_an_access (kind : TypedResourceOriginKind) (execution : AccessExecution) :
    (uncheckedCast environment (wordState kind) badCast).2 ≠ .accessed execution := by
  cases kind <;> intro impossible <;> cases impossible

abbrev recordResource : TypedResourceProtocol.Resource := ⟨1, 100, .structure 7, 2, [7, 9], 0, .initialization, true⟩
abbrev recordOrigin : OriginRecord := ⟨0, 1, 100, .structure 7, 2, .initialization⟩
abbrev recordPointer : Pointer := ⟨100, 1, recordView, none⟩
abbrev recordState : TypedResourceProtocol.State := (initializeResource environment initial recordRequest).1
abbrev differentTypeCast : CastRequest := ⟨recordPointer, wordView, .use .scalar⟩
abbrev differentTypePointer : Pointer := ⟨100, 1, wordView, some 1⟩
abbrev differentTypeCastExecution : CastExecution := ⟨1, recordResource, differentTypeCast, differentTypePointer⟩
abbrev differentTypeState : TypedResourceProtocol.State := (cast environment recordState differentTypeCast).1
abbrev differentTypeAccess : AccessRequest := ⟨differentTypePointer, .scalar⟩
abbrev differentTypeExecution : AccessExecution := ⟨2, recordResource, differentTypeAccess, .value 7⟩

def compatibleContext : AccessContext checked environment where
  trace := [.initialization recordRequest, .cast differentTypeCast]
  before := differentTypeState
  reachable := .cons rfl (.cons rfl (.nil _))
  original := recordOrigin
  recorded := by
    change EventRecord.origin recordOrigin ∈ [.origin recordOrigin, .cast differentTypeCastExecution]
    exact List.mem_cons_self
  request := differentTypeAccess
  execution := differentTypeExecution
  actual := rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

def compatibleConversionContext : CastContext checked environment where
  trace := [.initialization recordRequest]
  before := recordState
  reachable := .cons rfl (.nil _)
  original := recordOrigin
  recorded := by
    change EventRecord.origin recordOrigin ∈ [.origin recordOrigin]
    exact List.mem_cons_self
  request := differentTypeCast
  execution := differentTypeCastExecution
  actual := rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

theorem distinct_types_can_have_compatible_actual_access :
    compatibleContext.original.type ≠ compatibleContext.execution.request.pointer.view.type ∧
      (access environment differentTypeState differentTypeAccess).2 = .accessed differentTypeExecution :=
  ⟨by change TypeTag.structure 7 ≠ .scalar; decide, rfl⟩
theorem compatible_actual_access_is_not_type_confusion :
    ¬ IncompatibleTypedResourceAccess compatibleContext.model 0 differentTypeExecution :=
  checked_context_excludes_typeConfusion compatibleContext 0 differentTypeExecution
theorem compatible_conversion_has_correct_actual_result :
    ¬ IncorrectTypeConversion compatibleConversionContext.conversion () :=
  checked_cast_context_excludes_incorrectConversion compatibleConversionContext

abbrev sameNameCast : CastRequest := ⟨recordPointer, incompatibleRecordView, .use (.field 0)⟩
abbrev sameNamePointer : Pointer := ⟨100, 1, incompatibleRecordView, some 1⟩
abbrev sameNameCastExecution : CastExecution := ⟨1, recordResource, sameNameCast, sameNamePointer⟩
abbrev sameNameState : TypedResourceProtocol.State := (uncheckedCast environment recordState sameNameCast).1
abbrev sameNameAccess : AccessRequest := ⟨sameNamePointer, .field 0⟩
abbrev sameNameExecution : AccessExecution := ⟨2, recordResource, sameNameAccess, .undefined⟩

def sameNameContext : AccessContext unchecked environment where
  trace := [.initialization recordRequest, .cast sameNameCast]
  before := sameNameState
  reachable := .cons rfl (.cons rfl (.nil _))
  original := recordOrigin
  recorded := by
    change EventRecord.origin recordOrigin ∈ [.origin recordOrigin, .cast sameNameCastExecution]
    exact List.mem_cons_self
  request := sameNameAccess
  execution := sameNameExecution
  actual := rfl
  sameLifetime := rfl
  sameOccurrence := rfl
  sameAddress := rfl
  sameType := rfl
  sameLayout := rfl
  sameKind := rfl

theorem same_nominal_type_can_have_incompatible_access :
    IncompatibleTypedResourceAccess sameNameContext.model 0 sameNameExecution := by
  refine ⟨1, .initialization, .structure 7, .structure 7, 2, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    (by change (0 : Nat) < 2; decide), ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro compatible
  have impossible : (Except.ok false : Except Failure Bool) = .ok true := compatible.2.2
  cases impossible

theorem same_nominal_type_is_really_equal :
    sameNameContext.original.type = sameNameContext.execution.request.pointer.view.type := rfl

theorem unknown_pointer_is_explicit_error (history) :
    observePointer none history = (.error .unknownPointer, history ++ [.unknownPointer]) := rfl
theorem unknown_type_is_not_an_opaque_pointer (history) :
    observePointer (some ⟨100, 1, none, none, none⟩) history =
      (.error .unknownType, history ++ [.unknownType]) := rfl
theorem unknown_layout_is_not_a_default_layout (history) :
    observePointer (some ⟨100, 1, some (.structure 7), none, none⟩) history =
      (.error .unknownLayout, history ++ [.unknownLayout]) := rfl
theorem explicit_opaque_pointer_is_known (history) :
    observePointer (some ⟨100, 1, some .opaque, none, none⟩) history =
      (.ok ⟨100, 1, ⟨.opaque, none⟩, none⟩, history) := rfl
theorem missing_outcome_is_not_undefined (history) :
    (badContext .allocation).observeOutcome none history =
      (.error .unknownOutcome, history ++ [.unknownOutcome]) := rfl
theorem actual_undefined_observation_is_known (history) :
    (badContext .allocation).observeOutcome (some .undefined) history = (.ok .undefined, history) := rfl
theorem wrong_observed_value_is_retained_error (history) :
    compatibleContext.observeOutcome (some (.value 0)) history =
      (.error .inconsistentOutcome, history ++ [.inconsistentOutcome]) := rfl

end CWE.TypedResourceExamples
