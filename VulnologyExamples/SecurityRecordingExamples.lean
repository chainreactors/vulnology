import Vulnology.Mod.SecurityRecordingRuntime

namespace CWE.SecurityRecordingExamples
open SecurityRecordingRuntime

def environment : Environment where
  directory := fun entity => match entity with
    | .account => some ⟨.account,[.accountAlias]⟩
    | .document => some ⟨.document,[.documentAlias]⟩
  expectedCredential := fun _ => .first
  safeAction := fun entity => match entity with | .account => false | .document => true
  importantFields := fun kind => match kind with
    | .authenticated | .authenticationFailed | .preview => [.subject,.source,.verdict]
    | .heartbeat => []
  delivery := fun kind => match kind with
    | .authenticated | .authenticationFailed => .record
    | .preview => .display
    | .heartbeat => .either
  requiredDetails := fun kind => match kind with
    | .authenticated | .authenticationFailed => [.subject,.source,.verdict]
    | .preview | .heartbeat => []
  securityCritical := fun kind => match kind with
    | .authenticated | .authenticationFailed => true
    | .preview | .heartbeat => false
  canonicalRequired := fun kind => match kind with
    | .authenticated | .authenticationFailed | .preview => true
    | .heartbeat => false
  processingCapacity := 8
  sensitive := fun token => match token with | .credential _ => true | .event _ | .subject _ | .source _ | .verdict _ => false

abbrev request : Request := ⟨778,some (.authenticate .alice .account .accountAlias .second)⟩
abbrev actual : Actual := ⟨0,.authenticationFailed,.alice,some .account,some .accountAlias,some .account,some false,some .second⟩
abbrev fullRecord : Entry := ⟨0,[.event 0,.subject .account,.source .alice,.verdict false]⟩
abbrev aliasRecord : Entry := ⟨0,[.event 0,.subject .accountAlias,.source .alice,.verdict false]⟩
abbrev sparseRecord : Entry := ⟨0,[.event 0,.subject .account,.verdict false]⟩
abbrev splitPrefix : Entry := ⟨0,[.event 0,.subject .account,.source .alice]⟩
abbrev silent : Program := { faithful with channel := .suppress }
abbrev alternate : Program := { faithful with names := .supplied }
abbrev incomplete : Program := { faithful with source := false }
abbrev displayOnly : Program := { faithful with channel := .display }
abbrev bothNames : Program := { faithful with names := .both }
abbrev noisy : Program := { faithful with copies := .triple }
abbrev leaky : Program := { faithful with secret := true }
abbrev split : Program := { faithful with split := true }
def output (program : Program) (credits : Option Nat := some 8) : Machine :=
  evaluate program (some environment) request (initial credits)

/-- Every raw typed input occurs in this full finite inputs, including names
that do not bind to the requested entity and the unsupported opcode. -/
abbrev actors : List Actor := [.alice,.bob]
abbrev entities : List Entity := [.account,.document]
abbrev allNames : List Name := [.account,.accountAlias,.document,.documentAlias]
abbrev credentials : List Credential := [.first,.second]
def inputs : List Input :=
  actors.flatMap (fun actor => entities.flatMap (fun entity => allNames.flatMap (fun name =>
    credentials.map (Input.authenticate actor entity name)))) ++
  actors.flatMap (fun actor => entities.flatMap (fun entity => allNames.map (Input.preview actor entity))) ++
  actors.map Input.heartbeat ++ [.unsupported]
def boundNames : Entity → List Name
  | .account => [.account,.accountAlias]
  | .document => [.document,.documentAlias]
def legalInputs : List Input :=
  actors.flatMap (fun actor => entities.flatMap (fun entity => (boundNames entity).flatMap (fun name =>
    credentials.map (Input.authenticate actor entity name)))) ++
  actors.flatMap (fun actor => entities.flatMap (fun entity => (boundNames entity).map (Input.preview actor entity))) ++
  actors.map Input.heartbeat

theorem finite_input_universe_is_complete (input : Input) : input ∈ inputs := by
  cases input with
  | authenticate actor entity name credential => cases actor <;> cases entity <;> cases name <;> cases credential <;> decide
  | preview actor entity name => cases actor <;> cases entity <;> cases name <;> decide
  | heartbeat actor => cases actor <;> decide
  | unsupported => decide

theorem finite_domain_cardinality : inputs.length = 51 ∧ legalInputs.length = 26 := ⟨rfl,rfl⟩

private theorem legal_certificates : legalInputs.all (fun input =>
    certificate environment (evaluate faithful (some environment) ⟨778,some input⟩ (initial (some 8)))) = true := by decide
private theorem legal_available : legalInputs.all (fun input =>
    let result := evaluate faithful (some environment) ⟨778,some input⟩ (initial (some 8))
    result.failure.isNone && result.processedRequests == 1 && result.events.length == 1) = true := by decide

theorem all_legal_inputs_preserve_security_and_complete (input : Input) (legal : input ∈ legalInputs) :
    let result := evaluate faithful (some environment) ⟨778,some input⟩ (initial (some 8))
    Safe environment result ∧ result.failure = none ∧ result.processedRequests = 1 ∧ result.events.length = 1 := by
  refine ⟨certificate_sound _ _ (List.all_eq_true.mp legal_certificates input legal),?_⟩
  have available := List.all_eq_true.mp legal_available input legal
  simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,and_assoc] using available

theorem every_raw_input_has_explicit_approved_or_error_behavior :
    inputs.all (fun input =>
      let result := evaluate faithful (some environment) ⟨778,some input⟩ (initial (some 8))
      if legalInputs.contains input then result.failure.isNone
      else match input with
        | .unsupported => result.failure == some .unsupportedInput
        | .authenticate _ _ _ _ | .preview _ _ _ | .heartbeat _ => result.failure == some .unboundName) = true := by decide

theorem host_delivery_modes_are_executed (delivery : SecurityInformationDelivery) :
    let approved : Environment := { environment with delivery := fun _ => delivery }
    let result := evaluate faithful (some approved) request (initial (some 8))
    ¬ OmissionOfSecurityRelevantInformation (informationModel approved result) () ∧
    result.processedRequests = 1 ∧ result.failure = none := by
  cases delivery <;> exact ⟨information_complete_excludes_223 _ _ (by decide),rfl,rfl⟩

theorem credentials_drive_real_success_and_failure :
    (output faithful).events = [actual] ∧ (output faithful).successfulWork = 0 ∧
    (evaluate faithful (some environment) { request with input := some (.authenticate .alice .account .accountAlias .first) } (initial (some 8))).successfulWork = 1 ∧
    (output faithful).logs = [fullRecord] ∧ (output faithful).failure = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem omitted_security_information_is_223 :
    OmissionOfSecurityRelevantInformation (informationModel environment (output silent)) () := by
  refine ⟨trivial,(0,.source .alice),.record,⟨actual,by decide,rfl,.source,by decide,rfl⟩,
    delivery_from_event _ _ actual (by decide) (.source .alice) ⟨.source,by decide,rfl⟩,?_⟩
  change ¬ stored [] (0,.source .alice)
  simp [stored]

theorem missing_actual_critical_event_is_778 : InsufficientLogging (loggingModel environment (output silent)) () := by
  refine ⟨trivial,actual,by decide,rfl,Or.inl ?_⟩
  rintro ⟨entry,present,_⟩
  change entry ∈ [] at present
  cases present

theorem missing_actual_event_detail_is_778 : InsufficientLogging (loggingModel environment (output incomplete)) () := by
  refine ⟨trivial,actual,by decide,rfl,Or.inr ⟨(0,.source .alice),⟨rfl,.source,by decide,rfl⟩,?_⟩⟩
  change ¬ (0 = 0 ∧ stored [sparseRecord] (0,.source .alice))
  simp [stored,sparseRecord]

theorem bound_alternate_replaces_required_canonical_name :
    ObscuredSecurityInformationByAlternateName (namingModel environment (output alternate)) () := by
  refine ⟨trivial,aliasRecord,.account,.accountAlias,.account,by decide,
    ⟨actual,by decide,by decide,rfl,by decide⟩,
    ⟨actual,by decide,rfl,rfl,by decide⟩,
    ⟨actual,by decide,rfl,rfl⟩,rfl,
    ⟨⟨.account,[.accountAlias]⟩,rfl,Or.inr (by decide)⟩,by decide,by decide,by decide⟩

theorem canonical_and_alias_together_do_not_establish_224 :
    ¬ ObscuredSecurityInformationByAlternateName (namingModel environment (output bothNames)) () :=
  canonical_complete_excludes_224 _ _ (by decide)

theorem unknown_or_foreign_names_are_errors_not_aliases :
    (evaluate alternate (some environment) { request with input := some (.authenticate .alice .account .documentAlias .second) } (initial (some 8))).failure = some .unboundName ∧
    (evaluate alternate (some { environment with directory := fun _ => none }) request (initial (some 8))).failure = some .unknownCanonical ∧
    (evaluate alternate (some { environment with directory := fun _ => none }) request (initial (some 8))).events = [] := ⟨rfl,rfl,rfl⟩

theorem only_explicit_either_delivery_allows_display_to_substitute :
    let approved : Environment := { environment with delivery := fun _ => .either }
    let displayed := evaluate displayOnly (some approved) request (initial (some 8))
    ¬ OmissionOfSecurityRelevantInformation (informationModel approved displayed) () ∧
    InsufficientLogging (loggingModel approved displayed) () := by
  refine ⟨information_complete_excludes_223 _ _ (by decide),trivial,actual,by decide,rfl,Or.inl ?_⟩
  rintro ⟨entry,present,_⟩; change entry ∈ [] at present; cases present

theorem display_alone_does_not_fulfill_required_recording :
    OmissionOfSecurityRelevantInformation (informationModel environment (output displayOnly)) () ∧
    (output displayOnly).logs = [] ∧ (output displayOnly).display = [fullRecord] := by
  refine ⟨?_,rfl,rfl⟩
  refine ⟨trivial,(0,.source .alice),.record,⟨actual,by decide,rfl,.source,by decide,rfl⟩,
    delivery_from_event _ _ actual (by decide) (.source .alice) ⟨.source,by decide,rfl⟩,?_⟩
  change ¬ stored [] (0,.source .alice); simp [stored]

theorem record_alone_does_not_fulfill_required_display :
    let preview := evaluate { faithful with channel := .log } (some environment)
      ⟨223,some (.preview .alice .account .accountAlias)⟩ (initial (some 8))
    OmissionOfSecurityRelevantInformation (informationModel environment preview) () ∧
    preview.logs.length = 1 ∧ preview.display = [] := by
  refine ⟨?_,rfl,rfl⟩
  let event : Actual := ⟨0,.preview,.alice,some .account,some .accountAlias,some .account,some false,none⟩
  refine ⟨trivial,(0,.verdict false),.display,⟨event,by decide,rfl,.verdict,by decide,rfl⟩,
    delivery_from_event _ _ event (by decide) (.verdict false) ⟨.verdict,by decide,rfl⟩,?_⟩
  change ¬ stored [] (0,.verdict false); simp [stored]

theorem safety_preview_omission_does_not_require_security_critical_event :
    let preview := evaluate silent (some environment) ⟨223,some (.preview .alice .account .accountAlias)⟩ (initial (some 8))
    OmissionOfSecurityRelevantInformation (informationModel environment preview) () ∧
    ¬ InsufficientLogging (loggingModel environment preview) () := by
  refine ⟨?_,logging_complete_excludes_778 _ _ (by decide)⟩
  let event : Actual := ⟨0,.preview,.alice,some .account,some .accountAlias,some .account,some false,none⟩
  refine ⟨trivial,(0,.verdict false),.display,⟨event,by decide,rfl,.verdict,by decide,rfl⟩,
    delivery_from_event _ _ event (by decide) (.verdict false) ⟨.verdict,by decide,rfl⟩,?_⟩
  change ¬ stored [] (0,.verdict false); simp [stored]

theorem ordinary_heartbeat_omission_has_no_security_obligation :
    let beat := evaluate silent (some environment) ⟨223,some (.heartbeat .alice)⟩ (initial (some 8))
    Safe environment beat := certificate_sound _ _ (by decide)

theorem excessive_public_cells_hinder_real_processing :
    LoggingOfExcessiveData (handlingModel environment (output noisy)) () ∧
    (stream (output noisy)).length = 12 ∧
    (process 8 (output noisy)).eventKeys = [0,0] ∧
    (process 8 (output noisy)).remaining = fullRecord.tokens := by
  refine ⟨⟨trivial,⟨fullRecord,by decide⟩,by decide,Or.inl (by decide)⟩,rfl,rfl,rfl⟩

theorem independent_capacity_changes_excess_judgment :
    ¬ LoggingOfExcessiveData (handlingModel { environment with processingCapacity := 12 } (output noisy)) () :=
  acceptable_log_amount_excludes_779 (by decide)

private theorem full_record_is_public (token) (member : token ∈ fullRecord.tokens) : environment.sensitive token = false := by
  simp [fullRecord] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

theorem public_excess_is_not_sensitive_logging :
    LoggingOfExcessiveData (handlingModel environment (output noisy)) () ∧
    ¬ SensitiveInformationInLog (insertionModel environment (output noisy)) () := by
  refine ⟨excessive_public_cells_hinder_real_processing.1,?_⟩
  apply public_log_content_excludes_532
  intro entry present token contained
  change entry ∈ [fullRecord,fullRecord,fullRecord] at present
  have same : entry = fullRecord := by simpa using present
  subst entry
  exact full_record_is_public token contained

theorem compact_sensitive_logging_is_not_excess :
    SensitiveInformationInLog (insertionModel environment (output leaky)) () ∧ Safe environment (output leaky) := by
  refine ⟨?_,certificate_sound _ _ (by decide)⟩
  let entry : Entry := ⟨0,fullRecord.tokens ++ [.credential .second]⟩
  exact ⟨entry,.credential .second,⟨trivial,by decide,by decide,rfl⟩,by decide⟩

theorem partial_writer_failure_preserves_written_cells_and_unwritten_obligations :
    (output split (some 1)).events = [actual] ∧
    (output split (some 1)).logs = [splitPrefix] ∧
    (output split (some 1)).pending = [⟨0,[.event 0,.verdict false]⟩] ∧
    (output split (some 1)).failure = some .writerFull ∧
    (output split (some 1)).trace.length = 3 ∧
    InsufficientLogging (loggingModel environment (output split (some 1))) () := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,trivial,actual,by decide,rfl,
    Or.inr ⟨(0,.verdict false),⟨rfl,.verdict,by decide,rfl⟩,?_⟩⟩
  change ¬ (0 = 0 ∧ stored [splitPrefix] (0,.verdict false))
  simp [stored,splitPrefix]

theorem duplicate_write_failure_is_not_missing_event_information :
    (output noisy (some 1)).failure = some .writerFull ∧
    ¬ InsufficientLogging (loggingModel environment (output noisy (some 1))) () :=
  ⟨rfl,logging_complete_excludes_778 _ _ (by decide)⟩

theorem prior_same_values_cannot_substitute_for_new_event :
    let first := output faithful
    let second := evaluate silent (some environment) request first
    OmissionOfSecurityRelevantInformation (informationModel environment second) () ∧
    second.logs = [fullRecord] ∧ second.events.length = 2 := by
  refine ⟨?_,rfl,rfl⟩
  let next : Actual := { actual with key := 1 }
  refine ⟨trivial,(1,.source .alice),.record,⟨next,by decide,rfl,.source,by decide,rfl⟩,
    delivery_from_event _ _ next (by decide) (.source .alice) ⟨.source,by decide,rfl⟩,?_⟩
  change ¬ stored [fullRecord] (1,.source .alice); simp [stored,fullRecord]

theorem reporting_cannot_create_an_actual_record :
    let forged := { output silent with reportedWrites := 1 }
    forged.logs = [] ∧ forged.reportedWrites = 1 ∧
    InsufficientLogging (loggingModel environment forged) () := by
  refine ⟨rfl,rfl,trivial,actual,by decide,rfl,Or.inl ?_⟩
  rintro ⟨entry,present,_⟩; change entry ∈ [] at present; cases present

theorem unknown_context_input_writer_and_unsupported_are_explicit :
    (evaluate faithful none request (initial (some 8))).failure = some .unknownEnvironment ∧
    (evaluate faithful (some environment) ⟨778,none⟩ (initial (some 8))).failure = some .unknownInput ∧
    (evaluate faithful (some environment) ⟨778,some .unsupported⟩ (initial (some 8))).failure = some .unsupportedInput ∧
    (output faithful none).failure = some .unknownWriter ∧ (output faithful none).events = [actual] ∧
    (output faithful none).logs = [] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def deny : Operation := fun _ _ state =>
  match state.failure with | some _ => state | none => reject state .unsupportedInput

theorem deny_all_does_not_establish_legitimate_availability :
    Safe environment (deny (some environment) request (initial (some 8))) ∧
    (deny (some environment) request (initial (some 8))).processedRequests = 0 ∧
    (output faithful).processedRequests = 1 := ⟨certificate_sound _ _ (by decide),rfl,rfl⟩

theorem writer_error_preserves_prior_persisted_history :
    let previous := { output faithful with remainingWrites := none }
    let result := evaluate faithful (some environment) request previous
    result.logs = [fullRecord] ∧ result.events.length = 2 ∧
    result.failure = some .unknownWriter ∧ result.trace.length = 4 ∧ result.reportedWrites = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem first_error_and_all_partial_state_are_stable (program available requests item state reason history)
    (failed : state.failure = some reason) :
    evaluate program available item state = state ∧ run (evaluate program) available requests state = state ∧
    execute (evaluate program) available item state history = (state,history) :=
  ⟨evaluate_failed _ _ _ _ _ failed,run_failed _ _ _ _ _ failed,execute_failed _ _ _ _ _ _ failed⟩

theorem fresh_error_preserves_prior_audit (history) :
    (execute (evaluate faithful) none request (initial (some 8)) history).2 =
      history ++ [⟨778,⟨0,0,0,some .unknownEnvironment⟩⟩] := rfl

theorem every_fresh_execution_appends_exact_audit (operation available item state history)
    (fresh : state.failure = none) :
    execute operation available item state history =
      (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) :=
  execute_fresh _ _ _ _ _ fresh

end CWE.SecurityRecordingExamples
