import Vulnology.Mod.PasswordConfigurationRuntime

namespace CWE.PasswordConfigurationRuntime

theorem original_evaluation_preserved (request : Request) :
    (evaluate request).runtime = StorageMediumRuntime.evaluate request.original := rfl

theorem interpretation_preserved (request : Request) :
    (evaluate request).observation = inspectRaw request (evaluate request).runtime := rfl

theorem admitted_original_evaluation {request evaluation} (actual : Admitted request evaluation) :
    evaluation.runtime = StorageMediumRuntime.evaluate request.original := by
  rw [actual.canonical]
  rfl

theorem admitted_inspection {request evaluation} (actual : Admitted request evaluation) :
    inspectRaw request evaluation.runtime = .ok (.configured actual.actual) := by
  have same : evaluation.observation = inspectRaw request evaluation.runtime := by
    rw [actual.canonical]
    rfl
  exact same.symm.trans actual.accepted

theorem actual_original_storage {request evaluation} (actual : Admitted request evaluation) :
    (StorageMediumRuntime.evaluate request.original).state = .ok actual.actual.state ∧
    actual.storage ∈ actual.actual.state.storage := by
  refine ⟨?_,actual.actual.member⟩
  rw [← admitted_original_evaluation actual]
  exact actual.actual.evaluated

theorem actual_field_value_identity {request evaluation} (actual : Admitted request evaluation) :
    actual.field.value = .present actual.value := by
  have same : actual.value = actual.actual.identity :=
    (DataProtectionProtocol.carries_iff_information actual.storage.carrier actual.actual.identity).mp actual.carried
  exact actual.actual.fieldIdentity.trans (congrArg FieldValue.present same.symm)

theorem present_same_original_carrier {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) :
    (handling actual sensitive critical).Present request.original.occurrence
      actual.storage.carrier (.stored actual.storage.resource) := by
  refine ⟨⟨rfl,actual.actual.member⟩,actual.actual.member,?_,DataProtectionProtocol.carries_information _⟩
  simp [handling,StorageMediumRuntime.handlingAtStorage]

theorem configured_same_original_field {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) :
    (configuration actual sensitive critical).ConfiguredAt request.original.occurrence
      actual.storage.carrier actual.storage.resource :=
  ⟨⟨rfl,actual.actual.passwordKnown⟩,present_same_original_carrier actual sensitive critical,
    ⟨rfl,rfl,actual.actual.configurationKnown⟩⟩

theorem handling_present_iff {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) (carrier : StorageMediumRuntime.Carrier)
    (location : DataLocation StorageMediumRuntime.Resource Unit) :
    (handling actual sensitive critical).Present request.original.occurrence carrier location ↔
      carrier = actual.storage.carrier ∧ location = .stored actual.storage.resource := by
  constructor
  · intro present
    have same : some (actual.storage.carrier,DataLocation.stored actual.storage.resource) = some (carrier,location) := by
      simpa [handling,StorageMediumRuntime.handlingAtStorage] using present.2.2.1
    have pair := Option.some.inj same
    exact ⟨(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact present_same_original_carrier actual sensitive critical

/-- All concrete role classifications share this one same-carrier/resource
reduction. A platform label on another file cannot enter either variant. -/
theorem plaintext_configuration_role_iff {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) (role : Nat → StorageMediumRuntime.Resource → Prop) :
    (∃ carrier resource, (configuration actual sensitive critical).PlaintextAt
      request.original.occurrence carrier resource ∧ role request.original.occurrence resource) ↔
    DataProtectionProtocol.cleartext actual.storage.carrier ∧ role request.original.occurrence actual.storage.resource := by
  constructor
  · rintro ⟨carrier,resource,plaintext,roleKnown⟩
    obtain ⟨carrierSame,locationSame⟩ := (handling_present_iff actual sensitive critical carrier (.stored resource)).mp
      plaintext.1.2.1
    have resourceSame : resource = actual.storage.resource := DataLocation.stored.inj locationSame
    cases carrierSame
    cases resourceSame
    exact ⟨plaintext.2.2,roleKnown⟩
  · rintro ⟨clear,roleKnown⟩
    exact ⟨actual.storage.carrier,actual.storage.resource,
      ⟨configured_same_original_field actual sensitive critical,
        ⟨DataProtectionProtocol.carries_information _,clear⟩⟩,roleKnown⟩

theorem aspnet_classification_iff {request evaluation} (actual : Admitted request evaluation)
    (view : FrameworkObservation actual) (sensitive critical : Nat → Prop) :
    AspNetPlaintextPasswordInConfiguration (configuration actual sensitive critical) (frameworkModel actual view)
      request.original.occurrence ↔ DataProtectionProtocol.cleartext actual.storage.carrier ∧ view.roles.aspNet = true := by
  change (∃ carrier resource, _ ∧ (frameworkModel actual view).aspNet request.original.occurrence resource) ↔ _
  rw [plaintext_configuration_role_iff actual sensitive critical]
  simp [frameworkModel,atOccurrence]

theorem j2ee_classification_iff {request evaluation} (actual : Admitted request evaluation)
    (view : FrameworkObservation actual) (sensitive critical : Nat → Prop) :
    J2EEPlaintextPasswordInConfiguration (configuration actual sensitive critical) (frameworkModel actual view)
      request.original.occurrence ↔ DataProtectionProtocol.cleartext actual.storage.carrier ∧ view.roles.j2ee = true := by
  change (∃ carrier resource, _ ∧ (frameworkModel actual view).j2ee request.original.occurrence resource) ↔ _
  rw [plaintext_configuration_role_iff actual sensitive critical]
  simp [frameworkModel,atOccurrence]

theorem potential_reader_classification_iff {request evaluation} (actual : Admitted request evaluation)
    (view : ReaderObservation actual) (sensitive critical : Nat → Prop) :
    PasswordInConfigurationFile (configuration actual sensitive critical) (exposureModel actual view)
      request.original.occurrence ↔
      ∃ actor : Fin view.readers.length, view.readers[actor.val].knowsBefore = false := by
  constructor
  · rintro ⟨_,_,actor,_,_,ignorant⟩
    cases known : view.readers[actor.val].knowsBefore with
    | false => exact ⟨actor,known⟩
    | true => exact False.elim (ignorant ⟨rfl,rfl,known⟩)
  · rintro ⟨actor,ignorant⟩
    refine ⟨actual.storage.carrier,actual.storage.resource,actor,
      configured_same_original_field actual sensitive critical,⟨rfl,rfl⟩,?_⟩
    rintro ⟨_,_,known⟩
    exact Bool.noConfusion (ignorant.symm.trans known)

theorem different_occurrence_has_no_artifact {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) (occurrence : Nat)
    (different : occurrence ≠ request.original.occurrence) :
    (handling actual sensitive critical).artifact occurrence = none := by
  simp [handling,StorageMediumRuntime.handlingAtStorage,different]

theorem known_other_frameworks_exclude_variants {request evaluation} (actual : Admitted request evaluation)
    (view : FrameworkObservation actual) (sensitive critical : Nat → Prop)
    (notAspNet : view.roles.aspNet = false) (notJ2EE : view.roles.j2ee = false) :
    ¬ AspNetPlaintextPasswordInConfiguration (configuration actual sensitive critical) (frameworkModel actual view)
      request.original.occurrence ∧
    ¬ J2EEPlaintextPasswordInConfiguration (configuration actual sensitive critical) (frameworkModel actual view)
      request.original.occurrence := by
  constructor
  · rintro ⟨_,_,_,platform⟩
    exact Bool.noConfusion (notAspNet.symm.trans platform.2.2)
  · rintro ⟨_,_,_,platform⟩
    exact Bool.noConfusion (notJ2EE.symm.trans platform.2.2)

theorem reader_membership_and_capability_provenance {request evaluation} (actual : Admitted request evaluation)
    (reader : Reader actual) :
    ∃ domain, request.original.context.actors = some domain ∧ reader.actor ∈ domain ∧
      StorageMediumRuntime.capability request.original.context reader.actor actual.storage.resource.key .read = .ok true :=
  ⟨reader.domain,reader.domainKnown,reader.member,reader.allowed⟩

theorem reader_knowledge_provenance {request evaluation} (actual : Admitted request evaluation)
    (reader : Reader actual) :
    ∃ knowledge, actual.field.priorKnowledge = some knowledge ∧
      CheckedInput.lookupUnique Failure.unknownKnowledge Failure.ambiguousKnowledge reader.actor knowledge = .ok reader.knowsBefore :=
  ⟨reader.knowledge,reader.knowledgeKnown,reader.known⟩

theorem reader_snapshot_provenance {request evaluation} (actual : Admitted request evaluation)
    (reader : Reader actual) :
    ∃ located raw after,
      StorageMediumRuntime.rawRead request.original.context actual.storage.site
        (StorageMediumRuntime.machineAt actual.storage.snapshot) = .ok (located,raw) after ∧
      located.key = actual.storage.resource.key ∧ actual.storage.handle ∈ located.handles := reader.reading

theorem original_error_excludes_complete {request} (evaluation : Evaluation request)
    (failed : evaluation.runtime.error ≠ none) : ¬ BindingComplete evaluation :=
  fun complete => failed complete.1

theorem observation_error_excludes_complete {request} (evaluation : Evaluation request) (reason : Failure)
    (failed : evaluation.observation = .error reason) : ¬ BindingComplete evaluation := by
  rintro ⟨_,_,actual,accepted⟩
  rw [failed] at accepted
  contradiction

theorem audit_preserves_history (operation : (request : Request) → Evaluation request)
    (request : Request) (history : List Audit) :
    (execute operation request history).2 = history ++ [⟨request.original.occurrence,summarize (operation request)⟩] := rfl

theorem audit_preserves_complete_result (operation : (request : Request) → Evaluation request)
    (request : Request) (history : List Audit) :
    (execute operation request history).1 = operation request := rfl

theorem admission_propagates_typed_error {request} (evaluation : Evaluation request)
    (canonical : evaluation = evaluate request) (reason : Failure)
    (failed : evaluation.observation = .error reason) : admit request evaluation canonical = .error reason := by
  unfold admit
  split <;> rename_i inspected
  all_goals cases inspected.symm.trans failed <;> rfl

theorem admission_preserves_known_nonconfiguration {request} (evaluation : Evaluation request)
    (canonical : evaluation = evaluate request) (bound : BoundField request evaluation.runtime)
    (known : bound.field.configuration = some false)
    (observed : evaluation.observation = .ok (.notConfiguration bound known)) :
    admit request evaluation canonical = .ok none := by
  unfold admit
  split <;> rename_i inspected
  all_goals cases inspected.symm.trans observed <;> rfl

theorem framework_audit_preserves_history {request evaluation} (actual : Admitted request evaluation)
    (history : List ViewAudit) :
    (observeFrameworks actual history).2 = history ++ [⟨request.original.occurrence,
      ⟨.frameworks,match inspectFrameworks actual with
        | .ok _ => .admitted
        | .error reason => .error reason⟩⟩] := by
  cases inspected : inspectFrameworks actual <;>
    simp only [observeFrameworks,recordView,inspected,AuditedEvaluation.record]

theorem reader_audit_preserves_history {request evaluation} (actual : Admitted request evaluation)
    (history : List ViewAudit) :
    (observeReaders actual history).2 = history ++ [⟨request.original.occurrence,
      ⟨.readers,match inspectReaders actual with
        | .ok _ => .admitted
        | .error reason => .error reason⟩⟩] := by
  cases inspected : inspectReaders actual <;>
    simp only [observeReaders,recordView,inspected,AuditedEvaluation.record]

end CWE.PasswordConfigurationRuntime
