import Vulnology.CWE.InitializationExecution
import VulnologyExamples.InitializationExamples

/-! Scope, defaults, partial failures, lifetime reuse and missing/undefined
observations. Each error remains in the actual execution's audit history. -/
namespace CWE.InitializationExamples

open InitializationProtocol

def automaticRequest : CreateRequest := ⟨⟨10, .scalar, 1, [0]⟩, 1, .automatic⟩
def automatic : Snapshot unchecked environment := (start unchecked environment).after (.create automaticRequest)

theorem physical_automatic_zero_is_not_product_initialization :
    initializationState environment automatic.state cell = .ok .uninitialized ∧
    (automatic.state.heap.bind (fun heap => TypedResourceProtocol.lookupAddress heap.resources 10)).map
      TypedResourceProtocol.Resource.words = some [0] := ⟨rfl, rfl⟩

theorem automatic_zero_still_has_missing_variable_initialization :
    MissingVariableInitialization automatic.model whole 1 := by
  let obj : Object := ⟨pointer, 1, 0, .automatic⟩
  let res : TypedResourceProtocol.Resource := ⟨1, 10, .scalar, 1, [0], 0, .initialization, true⟩
  refine ⟨⟨obj, res, scalarSpecification, rfl, rfl⟩, ?_⟩
  exact automatic.missingResource_of_knownState (object := obj) (resource := res)
    (settings := scalarSpecification) rfl rfl (by decide) rfl

def acceptedAutomaticRequest : CreateRequest := { automaticRequest with specification := 5 }
def acceptedAutomatic : Snapshot checked environment := (start checked environment).after (.create acceptedAutomaticRequest)

theorem approved_automatic_initializer_really_completes :
    initializationState environment acceptedAutomatic.state whole = .ok .initialized ∧
    approved environment acceptedAutomatic.state whole = .ok true ∧
    lookupAssignment acceptedAutomatic.state.assignments 1 0 = some ⟨0, 1, 0, none, 0, .automatic⟩ :=
  ⟨rfl, rfl, rfl⟩

theorem automatic_permission_does_not_initialize_raw_storage :
    initializationState environment
      (create environment initial { acceptedAutomaticRequest with creation := .raw }).1 whole = .ok .uninitialized := rfl

def ordinaryEnvironment : Environment := { environment with uninitializedBehavior := some .ordinary }
def defaultRequest : CreateRequest := { automaticRequest with specification := 7 }
def defaultRaw : Snapshot unchecked ordinaryEnvironment := (start unchecked ordinaryEnvironment).after (.create defaultRequest)
def defaultResource : TypedResourceProtocol.Resource := ⟨1, 10, .scalar, 1, [0], 0, .initialization, true⟩
def defaultObject : Object := ⟨pointer, 7, 0, .automatic⟩
def defaultUse : Use := ⟨1, readRequest, 0, ⟨1, defaultResource, readRequest, .value 0⟩, .value 0⟩
def defaultContext : UseContext unchecked ordinaryEnvironment where
  toSnapshot := defaultRaw
  request := readRequest
  execution := defaultUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

theorem actual_language_default_can_have_unintended_result :
    UseOfUninitializedVariable defaultContext.model defaultUse := by
  refine ⟨⟨rfl, ?_⟩, cell, 1, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨defaultObject, defaultResource, defaultSpecification, rfl, ⟨⟨0, 1⟩, rfl, by decide⟩⟩
  · exact ⟨rfl, defaultObject, defaultResource, defaultSpecification, rfl, trivial⟩
  · exact ⟨defaultObject, defaultResource, defaultSpecification, rfl, rfl⟩

def bufferRequest : CreateRequest := { rawRequest with specification := 3 }
def buffer : Snapshot unchecked environment := (start unchecked environment).after (.create bufferRequest)
def bufferObject : Object := ⟨pointer, 3, 0, .raw⟩

theorem nonvariable_critical_resource_still_has_missing_initialization :
    MissingResourceInitialization buffer.model whole 1 :=
  buffer.missingResource_of_knownState (object := bufferObject) (resource := resource)
    (settings := bufferSpecification) rfl rfl (by decide) rfl

theorem nonvariable_resource_does_not_become_variable :
    ¬ MissingVariableInitialization buffer.model whole 1 := by
  rintro ⟨variableEvidence, _⟩
  have known : resolveTarget environment buffer.state whole = .ok (bufferObject, resource, bufferSpecification) := rfl
  have impossible := (targetSatisfies_iff_of_resolved known).mp variableEvidence
  change false = true at impossible
  cases impossible

def noncriticalRequest : CreateRequest := { rawRequest with specification := 4 }
def noncritical : Snapshot unchecked environment := (start unchecked environment).after (.create noncriticalRequest)
def noncriticalObject : Object := ⟨pointer, 4, 0, .raw⟩
def noncriticalContext : UseContext unchecked environment where
  toSnapshot := noncritical
  request := readRequest
  execution := rawUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

theorem missing_critical_definition_keeps_critical_requirement :
    ¬ MissingResourceInitialization noncritical.model whole 1 := by
  rintro ⟨_, criticalEvidence, _⟩
  have known : resolveTarget environment noncritical.state whole = .ok (noncriticalObject, resource, noncriticalSpecification) := rfl
  have impossible := (targetSatisfies_iff_of_resolved known).mp criticalEvidence
  change false = true at impossible
  cases impossible

theorem actual_uninitialized_variable_use_needs_no_critical_label :
    UseOfUninitializedVariable noncriticalContext.model rawUse := by
  refine ⟨⟨rfl, trivial⟩, cell, 1, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨rfl, noncriticalObject, resource, noncriticalSpecification, rfl, trivial⟩
  · exact ⟨noncriticalObject, resource, noncriticalSpecification, rfl, rfl⟩

def lateRequest : CreateRequest := { rawRequest with specification := 6 }
def early : Snapshot unchecked environment := (start unchecked environment).after (.create lateRequest)
def lateObject : Object := ⟨pointer, 6, 0, .raw⟩

def earlyRead : UseContext unchecked environment where
  toSnapshot := early
  request := readRequest
  execution := rawUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

def earlyAttempt : AttemptContext unchecked environment where
  toSnapshot := early
  request := wrongInitializer
  execution := wrongAttempt
  actual := rfl
  sameRequest := rfl

theorem initialization_deadline_is_independent_of_creation :
    ¬ MissingResourceInitialization early.model whole 1 := by
  rintro ⟨_, _, dueEvidence, _⟩
  have known : resolveTarget environment early.state whole = .ok (lateObject, resource, lateSpecification) := rfl
  have impossible := (targetSatisfies_iff_of_resolved known).mp dueEvidence
  change 20 ≤ 1 at impossible
  omega

theorem partial_store_failure_preserves_actual_prefix :
    (initializeResource environment pairRaw.state ⟨pairPointer, [(.field 0, some 0), (.field 1, none)]⟩).2 =
      .refused .missingValue ∧
    lookupAssignment
      (initializeResource environment pairRaw.state ⟨pairPointer, [(.field 0, some 0), (.field 1, none)]⟩).1.assignments 1 0 =
      some ⟨1, 1, 0, some 99, 0, .explicit⟩ ∧
    (initializeResource environment pairRaw.state ⟨pairPointer, [(.field 0, some 0), (.field 1, none)]⟩).1.attempts = [] :=
  ⟨rfl, rfl, rfl⟩

theorem missing_assignment_value_is_never_zero :
    (store environment raw.state ⟨pointer, .scalar, none⟩).2 = .refused .missingValue ∧
    initializationState environment (store environment raw.state ⟨pointer, .scalar, none⟩).1 cell = .ok .uninitialized :=
  ⟨rfl, rfl⟩

theorem unknown_specification_is_explicit_error :
    (create { environment with specifications := none } initial rawRequest).2 = .refused .unknownSpecifications := rfl

theorem unknown_existing_specification_is_not_uninitialized :
    initializationState { environment with specifications := none } raw.state cell = .error .unknownSpecifications := rfl

theorem unknown_target_is_not_uninitialized : knowledge environment initial cell = none := rfl

theorem unknown_uninitialized_behavior_is_not_a_default_result :
    (uncheckedRead { environment with uninitializedBehavior := none } raw.state readRequest).2 =
      .refused .unknownUninitializedBehavior ∧
    (uncheckedRead { environment with uninitializedBehavior := none } raw.state readRequest).1.uses = [] := ⟨rfl, rfl⟩

def undefinedEnvironment : Environment := { environment with uninitializedBehavior := some .undefined }
def undefinedRaw : Snapshot unchecked undefinedEnvironment := (start unchecked undefinedEnvironment).after (.create rawRequest)
def undefinedUse : Use := { rawUse with outcome := .undefined }
def undefinedContext : UseContext unchecked undefinedEnvironment where
  toSnapshot := undefinedRaw
  request := readRequest
  execution := undefinedUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl
def afterUndefined : Snapshot unchecked undefinedEnvironment := undefinedRaw.after (.read readRequest)

theorem known_undefined_is_still_actual_uninitialized_use :
    UseOfUninitializedResource undefinedContext.model undefinedUse :=
  undefinedContext.uninitializedResource_of_knownState (object := object) (resource := resource)
    (settings := scalarSpecification) rfl rfl

theorem undefined_does_not_restore_old_heap_or_initialization :
    afterUndefined.state.heap = none ∧ knowledge undefinedEnvironment afterUndefined.state cell = none := ⟨rfl, rfl⟩

theorem no_stores_or_allocations_resume_after_undefined :
    (store undefinedEnvironment afterUndefined.state ⟨pointer, .scalar, some 0⟩).2 = .refused .unknownHeap ∧
    (create undefinedEnvironment afterUndefined.state rawRequest).2 = .refused .unknownHeap := ⟨rfl, rfl⟩

theorem absent_observation_keeps_prior_error_history :
    raw.observeState cell none [.missingValue] =
      (.error .unknownObservation, [.missingValue, .unknownObservation]) := rfl

theorem contradictory_observation_is_retained_error :
    raw.observeState cell (some .initialized) [.missingValue] =
      (.error .inconsistentObservation, [.missingValue, .inconsistentObservation]) := rfl

theorem actual_initialized_observation_is_available :
    correct.observeState cell (some .initialized) [.missingValue] = (.ok .initialized, [.missingValue]) := rfl

theorem unknown_target_observation_does_not_default_to_uninitialized :
    (start checked environment).observeState cell (some .uninitialized) [.missingValue] =
      (.error .unknownObject, [.missingValue, .unknownObject]) := rfl

def released : Snapshot unchecked environment := correct.after (.release pointer)
def replacement : Snapshot unchecked environment := released.after (.create rawRequest)
def replacementPointer : TypedResourceProtocol.Pointer := { pointer with lifetime := 2 }

theorem real_release_keeps_original_lifetime_inactive :
    (release correct.state pointer).2 = .released ∧
    initializationState environment released.state cell = .error (.heap .released) := ⟨rfl, rfl⟩

theorem address_reuse_does_not_borrow_old_initialization :
    (create environment released.state rawRequest).2 = .created replacementPointer ∧
    initializationState environment replacement.state ⟨2, some 0⟩ = .ok .uninitialized ∧
    initializationState environment replacement.state cell = .error (.heap .staleLifetime) := ⟨rfl, rfl, rfl⟩

theorem stale_pointer_store_cannot_initialize_replacement :
    (store environment replacement.state ⟨pointer, .scalar, some 0⟩).2 = .refused (.heap .staleLifetime) ∧
    initializationState environment
      (store environment replacement.state ⟨pointer, .scalar, some 0⟩).1 ⟨2, some 0⟩ = .ok .uninitialized := ⟨rfl, rfl⟩

theorem explicit_replacement_store_initializes_only_new_lifetime :
    initializationState environment
      (store environment replacement.state ⟨replacementPointer, .scalar, some 0⟩).1 ⟨2, some 0⟩ = .ok .initialized := rfl

theorem refused_store_retains_entire_audit_prefix :
    (store environment raw.state ⟨pointer, .scalar, none⟩).1.audit =
      raw.state.audit ++ [⟨raw.state.current, some 1, .refused .missingValue⟩] := rfl

theorem refused_read_retains_entire_audit_prefix :
    (read environment raw.state readRequest).1.audit =
      raw.state.audit ++ [⟨raw.state.current, some 1, .refused .uninitializedGuard⟩] := rfl

def validCaller : CallerRequest := ⟨rawRequest, [(.scalar, some 0)], .scalar⟩
def missingCaller : CallerRequest := ⟨rawRequest, [], .scalar⟩

theorem complete_repaired_caller_has_real_zero_read :
    (run checked environment initial validCaller).2 = .used zeroUse := rfl

theorem complete_repaired_caller_stops_missing_initializer :
    (run checked environment initial missingCaller).2 = .refused .incorrectInitialization ∧
    (run checked environment initial missingCaller).1.uses = [] := ⟨rfl, rfl⟩

theorem complete_unsafe_caller_really_uses_uninitialized_cell :
    (run unchecked environment initial missingCaller).2 = .used { rawUse with occurrence := 2 } := rfl

end CWE.InitializationExamples
