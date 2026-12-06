import Vulnology.CWE.InitializationExecution

/-! Genuine initialization, assignment, failed/partial paths and actual use.
Raw physical values are explicit and never masquerade as application setup. -/
namespace CWE.InitializationExamples

open InitializationProtocol

def scalarSpecification : Specification := ⟨1, true, true, 0, false, [⟨0, 0⟩]⟩
def pairSpecification : Specification := ⟨2, true, true, 0, false, [⟨0, 0⟩, ⟨1, 1⟩]⟩
def bufferSpecification : Specification := ⟨3, true, false, 0, false, [⟨0, 0⟩]⟩
def noncriticalSpecification : Specification := ⟨4, false, true, 0, false, [⟨0, 0⟩]⟩
def acceptedAutomaticSpecification : Specification := ⟨5, true, true, 0, true, [⟨0, 0⟩]⟩
def lateSpecification : Specification := ⟨6, true, true, 20, false, [⟨0, 0⟩]⟩
def defaultSpecification : Specification := ⟨7, true, true, 0, false, [⟨0, 1⟩]⟩

def environment : Environment := ⟨
  ⟨some [⟨1, .scalar, 1, 1⟩, ⟨2, .structure, 2, 1⟩],
   some [⟨.scalar, 1, .scalar, 1, .scalar⟩,
     ⟨.structure 1, 2, .structure 1, 2, .field 0⟩,
     ⟨.structure 1, 2, .structure 1, 2, .field 1⟩]⟩,
  some [scalarSpecification, pairSpecification, bufferSpecification, noncriticalSpecification,
    acceptedAutomaticSpecification, lateSpecification, defaultSpecification], some .indeterminate⟩

def start (program : Program) (environment : Environment) : Snapshot program environment := ⟨[], initial, .nil _⟩
def pointer : TypedResourceProtocol.Pointer := ⟨10, 1, ⟨.scalar, some 1⟩, none⟩
def rawRequest : CreateRequest := ⟨⟨10, .scalar, 1, [77]⟩, 1, .raw⟩
def raw : Snapshot unchecked environment := (start unchecked environment).after (.create rawRequest)
def whole : Target := ⟨1, none⟩
def cell : Target := ⟨1, some 0⟩
def object : Object := ⟨pointer, 1, 0, .raw⟩
def resource : TypedResourceProtocol.Resource := ⟨1, 10, .scalar, 1, [77], 0, .allocation, true⟩
def readRequest : TypedResourceProtocol.AccessRequest := ⟨pointer, .scalar⟩
def rawCore : TypedResourceProtocol.AccessExecution := ⟨1, resource, readRequest, .value 77⟩
def rawUse : Use := ⟨1, readRequest, 0, rawCore, .indeterminate 77⟩
def rawContext : UseContext unchecked environment where
  toSnapshot := raw
  request := readRequest
  execution := rawUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

theorem real_origin_has_machine_assigned_lifetime :
    (create environment initial rawRequest).2 = .created pointer := rfl

theorem raw_storage_is_known_uninitialized : initializationState environment raw.state cell = .ok .uninitialized := rfl

theorem missing_critical_resource_needs_no_use : MissingResourceInitialization raw.model whole 1 :=
  raw.missingResource_of_knownState (object := object) (resource := resource)
    (settings := scalarSpecification) rfl rfl (by decide) rfl

theorem missing_critical_variable_needs_no_use : MissingVariableInitialization raw.model whole 1 :=
  ⟨⟨object, resource, scalarSpecification, rfl, rfl⟩, missing_critical_resource_needs_no_use⟩

theorem missing_resource_really_has_no_use : raw.state.uses = [] := rfl

theorem missing_initialization_violates_complete_contract : ImproperInitialization raw.model whole 1 :=
  raw.improper_of_knownViolation (object := object) (resource := resource)
    (settings := scalarSpecification) rfl (by decide) rfl

theorem actual_read_of_same_uninitialized_cell : UseOfUninitializedResource rawContext.model rawUse :=
  rawContext.uninitializedResource_of_knownState (object := object) (resource := resource)
    (settings := scalarSpecification) rfl rfl

theorem same_variable_use_has_indeterminate_result : UseOfUninitializedVariable rawContext.model rawUse := by
  refine ⟨⟨rfl, trivial⟩, cell, 1, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨rfl, object, resource, scalarSpecification, rfl, trivial⟩
  · exact ⟨object, resource, scalarSpecification, rfl, rfl⟩

theorem real_indeterminate_read_preserves_actual_bits :
    (uncheckedRead environment raw.state readRequest).2 = .used rawUse := rfl

theorem checked_raw_read_refuses_before_actual_use :
    (read environment raw.state readRequest).2 = .refused .uninitializedGuard ∧
    (read environment raw.state readRequest).1.uses = [] := ⟨rfl, rfl⟩

def zeroInitializer : InitializerRequest := ⟨pointer, [(.scalar, some 0)]⟩
def correct : Snapshot unchecked environment := raw.after (.initializeResource zeroInitializer)
def zeroAttempt : Attempt := ⟨2, zeroInitializer⟩
def correctContext : AttemptContext unchecked environment where
  toSnapshot := raw
  request := zeroInitializer
  execution := zeroAttempt
  actual := rfl
  sameRequest := rfl

theorem explicit_zero_really_changes_same_heap_word :
    (correct.state.heap.bind (fun heap => TypedResourceProtocol.lookupAddress heap.resources 10)).map
      TypedResourceProtocol.Resource.words = some [0] := rfl

theorem explicit_zero_has_real_assignment_evidence :
    lookupAssignment correct.state.assignments 1 0 = some ⟨1, 1, 0, some 77, 0, .explicit⟩ := rfl

theorem explicit_correct_zero_is_initialized : initializationState environment correct.state cell = .ok .initialized := rfl

theorem explicit_correct_zero_meets_full_contract : approved environment correct.state whole = .ok true := rfl

theorem correct_zero_is_not_improper_initialization : ¬ ImproperInitialization correct.model whole 3 := by
  rintro ⟨_, _, _, bad⟩
  change (Except.ok true : Except Failure Bool) = .ok false at bad
  cases bad

theorem correct_zero_is_not_missing_initialization : ¬ MissingVariableInitialization correct.model whole 3 := by
  rintro ⟨_, _, _, _, missing⟩
  change some InitializationState.initialized = some InitializationState.uninitialized at missing
  cases missing

theorem correct_zero_attempt_is_not_incorrect : ¬ IncorrectResourceInitialization correctContext.model zeroAttempt := by
  rintro ⟨⟨_, bad⟩, _⟩
  change (Except.ok true : Except Failure Bool) = .ok false at bad
  cases bad

def zeroResource : TypedResourceProtocol.Resource := { resource with words := [0] }
def zeroCore : TypedResourceProtocol.AccessExecution := ⟨1, zeroResource, readRequest, .value 0⟩
def zeroUse : Use := ⟨3, readRequest, 0, zeroCore, .value 0⟩
def checkedRaw : Snapshot checked environment := (start checked environment).after (.create rawRequest)
def checkedCorrect : Snapshot checked environment := checkedRaw.after (.initializeResource zeroInitializer)
def zeroUseContext : UseContext checked environment where
  toSnapshot := checkedCorrect
  request := readRequest
  execution := zeroUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

theorem repaired_read_really_returns_zero : (read environment checkedCorrect.state readRequest).2 = .used zeroUse := rfl

theorem repaired_valid_read_excludes_uninitialized_resource : ¬ UseOfUninitializedResource zeroUseContext.model zeroUse :=
  checked_context_excludes_uninitializedResourceUse zeroUseContext rfl zeroUse

theorem repaired_valid_read_excludes_uninitialized_variable : ¬ UseOfUninitializedVariable zeroUseContext.model zeroUse :=
  checked_context_excludes_uninitializedVariableUse zeroUseContext rfl zeroUse

def wrongInitializer : InitializerRequest := ⟨pointer, [(.scalar, some 9)]⟩
def wrong : Snapshot unchecked environment := raw.after (.initializeResource wrongInitializer)
def wrongAttempt : Attempt := ⟨2, wrongInitializer⟩
def wrongContext : AttemptContext unchecked environment where
  toSnapshot := raw
  request := wrongInitializer
  execution := wrongAttempt
  actual := rfl
  sameRequest := rfl

theorem wrong_explicit_value_is_initialized_but_incorrect :
    initializationState environment wrong.state whole = .ok .initialized ∧
    approved environment wrong.state whole = .ok false := ⟨rfl, rfl⟩

theorem wrong_initializer_is_real_incorrect_attempt : IncorrectResourceInitialization wrongContext.model wrongAttempt := by
  refine ⟨⟨rfl, rfl⟩, whole, 3, ?_, ⟨rfl, rfl, rfl⟩⟩
  exact ⟨rfl, object, { resource with words := [9] }, scalarSpecification, rfl, trivial⟩

theorem wrong_initializer_violates_independent_class_contract : ImproperInitialization wrong.model whole 3 :=
  wrong.improper_of_knownViolation (object := object) (resource := { resource with words := [9] })
    (settings := scalarSpecification) rfl (by decide) rfl

theorem incorrect_is_not_missing_initialization : ¬ MissingResourceInitialization wrong.model whole 3 := by
  rintro ⟨_, _, _, missing⟩
  change some InitializationState.initialized = some InitializationState.uninitialized at missing
  cases missing

theorem checked_initializer_refuses_incorrect_completion :
    (initializeResource environment raw.state wrongInitializer).2 = .refused .incorrectInitialization := rfl

theorem refused_incorrect_completion_keeps_real_store_and_error :
    (initializeResource environment raw.state wrongInitializer).1.attempts = [] ∧
    lookupAssignment (initializeResource environment raw.state wrongInitializer).1.assignments 1 0 =
      some ⟨1, 1, 0, some 77, 9, .explicit⟩ := ⟨rfl, rfl⟩

def pairPointer : TypedResourceProtocol.Pointer := ⟨20, 1, ⟨.structure 1, some 2⟩, none⟩
def pairRequest : CreateRequest := ⟨⟨20, .structure 1, 2, [99, 88]⟩, 2, .raw⟩
def pairRaw : Snapshot unchecked environment := (start unchecked environment).after (.create pairRequest)
def partialInitializer : InitializerRequest := ⟨pairPointer, [(.field 0, some 0)]⟩
def partiallyInitialized : Snapshot unchecked environment := pairRaw.after (.initializeResource partialInitializer)
def pairObject : Object := ⟨pairPointer, 2, 0, .raw⟩
def pairResource : TypedResourceProtocol.Resource := ⟨1, 20, .structure 1, 2, [0, 88], 0, .allocation, true⟩

theorem partial_initialization_changes_only_real_selected_cell :
    (partiallyInitialized.state.heap.bind (fun heap => TypedResourceProtocol.lookupAddress heap.resources 20)).map
      TypedResourceProtocol.Resource.words = some [0, 88] := rfl

theorem partial_initialization_keeps_per_cell_knowledge :
    initializationState environment partiallyInitialized.state ⟨1, some 0⟩ = .ok .initialized ∧
    initializationState environment partiallyInitialized.state ⟨1, some 1⟩ = .ok .uninitialized ∧
    initializationState environment partiallyInitialized.state whole = .ok .uninitialized := ⟨rfl, rfl, rfl⟩

theorem missing_second_field_is_still_missing_resource : MissingResourceInitialization partiallyInitialized.model whole 3 :=
  partiallyInitialized.missingResource_of_knownState (object := pairObject) (resource := pairResource)
    (settings := pairSpecification) rfl rfl (by decide) rfl

def partialAttempt : Attempt := ⟨2, partialInitializer⟩
def partialContext : AttemptContext unchecked environment where
  toSnapshot := pairRaw
  request := partialInitializer
  execution := partialAttempt
  actual := rfl
  sameRequest := rfl

theorem partial_completed_initializer_is_incorrect : IncorrectResourceInitialization partialContext.model partialAttempt := by
  refine ⟨⟨rfl, rfl⟩, whole, 3, ?_, ⟨rfl, rfl, rfl⟩⟩
  exact ⟨rfl, pairObject, pairResource, pairSpecification, rfl, trivial⟩

def secondRead : TypedResourceProtocol.AccessRequest := ⟨pairPointer, .field 1⟩
def secondCore : TypedResourceProtocol.AccessExecution := ⟨1, pairResource, secondRead, .value 88⟩
def secondUse : Use := ⟨3, secondRead, 1, secondCore, .indeterminate 88⟩
def secondContext : UseContext unchecked environment where
  toSnapshot := partiallyInitialized
  request := secondRead
  execution := secondUse
  actual := rfl
  sameRequest := rfl
  sameLifetime := rfl
  sameIndex := rfl
  sameOccurrence := rfl

theorem actual_use_of_partial_uninitialized_field : UseOfUninitializedResource secondContext.model secondUse :=
  secondContext.uninitializedResource_of_knownState (object := pairObject) (resource := pairResource)
    (settings := pairSpecification) rfl rfl

theorem other_initialized_field_cannot_substitute_for_this_use :
    secondContext.target = ⟨1, some 1⟩ ∧ initializationState environment partiallyInitialized.state ⟨1, some 0⟩ = .ok .initialized :=
  ⟨rfl, rfl⟩

theorem reading_initialized_field_succeeds_after_partial_setup :
    (read environment partiallyInitialized.state ⟨pairPointer, .field 0⟩).2 =
      .used ⟨3, ⟨pairPointer, .field 0⟩, 0, ⟨1, pairResource, ⟨pairPointer, .field 0⟩, .value 0⟩, .value 0⟩ := rfl

end CWE.InitializationExamples
