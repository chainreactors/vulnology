import VulnologyExamples.SecurityRecordingExamples

namespace VulnologyTests.Proofs.SecurityRecordingExamples

theorem security_recording_finite_input_universe_is_complete : (
∀ (input : CWE.SecurityRecordingRuntime.Input),
  input ∈ CWE.SecurityRecordingExamples.inputs
) :=
CWE.SecurityRecordingExamples.finite_input_universe_is_complete

theorem security_recording_finite_domain_cardinality : (
CWE.SecurityRecordingExamples.inputs.length = 51 ∧
  CWE.SecurityRecordingExamples.legalInputs.length = 26
) :=
CWE.SecurityRecordingExamples.finite_domain_cardinality

theorem security_recording_all_legal_inputs_preserve_security_and_complete : (
∀
  (input : CWE.SecurityRecordingRuntime.Input),
  input ∈ CWE.SecurityRecordingExamples.legalInputs →
    let result :=
      CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
        (some CWE.SecurityRecordingExamples.environment) { occurrence := 778, input := some input }
        (CWE.SecurityRecordingRuntime.initial (some 8));
    CWE.SecurityRecordingRuntime.Safe CWE.SecurityRecordingExamples.environment result ∧
      result.failure = none ∧ result.processedRequests = 1 ∧ result.events.length = 1
) :=
CWE.SecurityRecordingExamples.all_legal_inputs_preserve_security_and_complete

theorem security_recording_every_raw_input_has_explicit_approved_or_error_behavior : (
(CWE.SecurityRecordingExamples.inputs.all
    fun input =>
    let result :=
      CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
        (some CWE.SecurityRecordingExamples.environment) { occurrence := 778, input := some input }
        (CWE.SecurityRecordingRuntime.initial (some 8));
    if CWE.SecurityRecordingExamples.legalInputs.contains input = true then result.failure.isNone
    else
      match input with
      | CWE.SecurityRecordingRuntime.Input.unsupported =>
        result.failure == some CWE.SecurityRecordingRuntime.Failure.unsupportedInput
      | CWE.SecurityRecordingRuntime.Input.authenticate actor entity name credential =>
        result.failure == some CWE.SecurityRecordingRuntime.Failure.unboundName
      | CWE.SecurityRecordingRuntime.Input.preview actor entity name =>
        result.failure == some CWE.SecurityRecordingRuntime.Failure.unboundName
      | CWE.SecurityRecordingRuntime.Input.heartbeat actor =>
        result.failure == some CWE.SecurityRecordingRuntime.Failure.unboundName) =
  true
) :=
CWE.SecurityRecordingExamples.every_raw_input_has_explicit_approved_or_error_behavior

theorem security_recording_host_delivery_modes_are_executed : (
∀ (delivery : CWE.SecurityInformationDelivery),
  let approved :=
    let __src := CWE.SecurityRecordingExamples.environment;
    { directory := __src.directory, expectedCredential := __src.expectedCredential, safeAction := __src.safeAction,
      importantFields := __src.importantFields, delivery := fun x => delivery, requiredDetails := __src.requiredDetails,
      securityCritical := __src.securityCritical, canonicalRequired := __src.canonicalRequired,
      processingCapacity := __src.processingCapacity, sensitive := __src.sensitive };
  let result :=
    CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful (some approved)
      CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8));
  ¬CWE.OmissionOfSecurityRelevantInformation (CWE.SecurityRecordingRuntime.informationModel approved result) () ∧
    result.processedRequests = 1 ∧ result.failure = none
) :=
CWE.SecurityRecordingExamples.host_delivery_modes_are_executed

theorem security_recording_credentials_drive_real_success_and_failure : (
(CWE.SecurityRecordingExamples.output
        CWE.SecurityRecordingRuntime.faithful).events =
    [CWE.SecurityRecordingExamples.actual] ∧
  (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful).successfulWork = 0 ∧
    (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
            (some CWE.SecurityRecordingExamples.environment)
            (let __src := CWE.SecurityRecordingExamples.request;
            { occurrence := __src.occurrence,
              input :=
                some
                  (CWE.SecurityRecordingRuntime.Input.authenticate CWE.SecurityRecordingRuntime.Actor.alice
                    CWE.SecurityRecordingRuntime.Entity.account CWE.SecurityRecordingRuntime.Name.accountAlias
                    CWE.SecurityRecordingRuntime.Credential.first) })
            (CWE.SecurityRecordingRuntime.initial (some 8))).successfulWork =
        1 ∧
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful).logs =
          [CWE.SecurityRecordingExamples.fullRecord] ∧
        (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful).failure = none
) :=
CWE.SecurityRecordingExamples.credentials_drive_real_success_and_failure

theorem security_recording_omitted_security_information_is_223 : (
CWE.OmissionOfSecurityRelevantInformation
  (CWE.SecurityRecordingRuntime.informationModel CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.silent))
  ()
) :=
CWE.SecurityRecordingExamples.omitted_security_information_is_223

theorem security_recording_missing_actual_critical_event_is_778 : (
CWE.InsufficientLogging
  (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.silent))
  ()
) :=
CWE.SecurityRecordingExamples.missing_actual_critical_event_is_778

theorem security_recording_missing_actual_event_detail_is_778 : (
CWE.InsufficientLogging
  (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.incomplete))
  ()
) :=
CWE.SecurityRecordingExamples.missing_actual_event_detail_is_778

theorem security_recording_bound_alternate_replaces_required_canonical_name : (
CWE.ObscuredSecurityInformationByAlternateName
  (CWE.SecurityRecordingRuntime.namingModel CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.alternate))
  ()
) :=
CWE.SecurityRecordingExamples.bound_alternate_replaces_required_canonical_name

theorem security_recording_canonical_and_alias_together_do_not_establish_224 : (
¬CWE.ObscuredSecurityInformationByAlternateName
    (CWE.SecurityRecordingRuntime.namingModel CWE.SecurityRecordingExamples.environment
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.bothNames))
    ()
) :=
CWE.SecurityRecordingExamples.canonical_and_alias_together_do_not_establish_224

theorem security_recording_unknown_or_foreign_names_are_errors_not_aliases : (
(CWE.SecurityRecordingRuntime.evaluate
        CWE.SecurityRecordingExamples.alternate (some CWE.SecurityRecordingExamples.environment)
        (let __src := CWE.SecurityRecordingExamples.request;
        { occurrence := __src.occurrence,
          input :=
            some
              (CWE.SecurityRecordingRuntime.Input.authenticate CWE.SecurityRecordingRuntime.Actor.alice
                CWE.SecurityRecordingRuntime.Entity.account CWE.SecurityRecordingRuntime.Name.documentAlias
                CWE.SecurityRecordingRuntime.Credential.second) })
        (CWE.SecurityRecordingRuntime.initial (some 8))).failure =
    some CWE.SecurityRecordingRuntime.Failure.unboundName ∧
  (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.alternate
          (some
            (let __src := CWE.SecurityRecordingExamples.environment;
            { directory := fun x => none, expectedCredential := __src.expectedCredential,
              safeAction := __src.safeAction, importantFields := __src.importantFields, delivery := __src.delivery,
              requiredDetails := __src.requiredDetails, securityCritical := __src.securityCritical,
              canonicalRequired := __src.canonicalRequired, processingCapacity := __src.processingCapacity,
              sensitive := __src.sensitive }))
          CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8))).failure =
      some CWE.SecurityRecordingRuntime.Failure.unknownCanonical ∧
    (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.alternate
          (some
            (let __src := CWE.SecurityRecordingExamples.environment;
            { directory := fun x => none, expectedCredential := __src.expectedCredential,
              safeAction := __src.safeAction, importantFields := __src.importantFields, delivery := __src.delivery,
              requiredDetails := __src.requiredDetails, securityCritical := __src.securityCritical,
              canonicalRequired := __src.canonicalRequired, processingCapacity := __src.processingCapacity,
              sensitive := __src.sensitive }))
          CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8))).events =
      []
) :=
CWE.SecurityRecordingExamples.unknown_or_foreign_names_are_errors_not_aliases

theorem security_recording_only_explicit_either_delivery_allows_display_to_substitute : (
let approved :=
  let __src := CWE.SecurityRecordingExamples.environment;
  { directory := __src.directory, expectedCredential := __src.expectedCredential, safeAction := __src.safeAction,
    importantFields := __src.importantFields, delivery := fun x => CWE.SecurityInformationDelivery.either,
    requiredDetails := __src.requiredDetails, securityCritical := __src.securityCritical,
    canonicalRequired := __src.canonicalRequired, processingCapacity := __src.processingCapacity,
    sensitive := __src.sensitive };
let displayed :=
  CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.displayOnly (some approved)
    CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8));
¬CWE.OmissionOfSecurityRelevantInformation (CWE.SecurityRecordingRuntime.informationModel approved displayed) () ∧
  CWE.InsufficientLogging (CWE.SecurityRecordingRuntime.loggingModel approved displayed) ()
) :=
CWE.SecurityRecordingExamples.only_explicit_either_delivery_allows_display_to_substitute

theorem security_recording_display_alone_does_not_fulfill_required_recording : (
CWE.OmissionOfSecurityRelevantInformation
    (CWE.SecurityRecordingRuntime.informationModel CWE.SecurityRecordingExamples.environment
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.displayOnly))
    () ∧
  (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.displayOnly).logs = [] ∧
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.displayOnly).display =
      [CWE.SecurityRecordingExamples.fullRecord]
) :=
CWE.SecurityRecordingExamples.display_alone_does_not_fulfill_required_recording

theorem security_recording_record_alone_does_not_fulfill_required_display : (
let preview :=
  CWE.SecurityRecordingRuntime.evaluate
    (let __src := CWE.SecurityRecordingRuntime.faithful;
    { names := __src.names, source := __src.source, channel := CWE.SecurityRecordingRuntime.Channel.log,
      copies := __src.copies, secret := __src.secret, split := __src.split })
    (some CWE.SecurityRecordingExamples.environment)
    { occurrence := 223,
      input :=
        some
          (CWE.SecurityRecordingRuntime.Input.preview CWE.SecurityRecordingRuntime.Actor.alice
            CWE.SecurityRecordingRuntime.Entity.account CWE.SecurityRecordingRuntime.Name.accountAlias) }
    (CWE.SecurityRecordingRuntime.initial (some 8));
CWE.OmissionOfSecurityRelevantInformation
    (CWE.SecurityRecordingRuntime.informationModel CWE.SecurityRecordingExamples.environment preview) () ∧
  preview.logs.length = 1 ∧ preview.display = []
) :=
CWE.SecurityRecordingExamples.record_alone_does_not_fulfill_required_display

theorem security_recording_safety_preview_omission_does_not_require_security_critical_event : (
let preview :=
  CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.silent
    (some CWE.SecurityRecordingExamples.environment)
    { occurrence := 223,
      input :=
        some
          (CWE.SecurityRecordingRuntime.Input.preview CWE.SecurityRecordingRuntime.Actor.alice
            CWE.SecurityRecordingRuntime.Entity.account CWE.SecurityRecordingRuntime.Name.accountAlias) }
    (CWE.SecurityRecordingRuntime.initial (some 8));
CWE.OmissionOfSecurityRelevantInformation
    (CWE.SecurityRecordingRuntime.informationModel CWE.SecurityRecordingExamples.environment preview) () ∧
  ¬CWE.InsufficientLogging (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment preview)
      ()
) :=
CWE.SecurityRecordingExamples.safety_preview_omission_does_not_require_security_critical_event

theorem security_recording_ordinary_heartbeat_omission_has_no_security_obligation : (
let beat :=
  CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.silent
    (some CWE.SecurityRecordingExamples.environment)
    { occurrence := 223,
      input := some (CWE.SecurityRecordingRuntime.Input.heartbeat CWE.SecurityRecordingRuntime.Actor.alice) }
    (CWE.SecurityRecordingRuntime.initial (some 8));
CWE.SecurityRecordingRuntime.Safe CWE.SecurityRecordingExamples.environment beat
) :=
CWE.SecurityRecordingExamples.ordinary_heartbeat_omission_has_no_security_obligation

theorem security_recording_excessive_public_cells_hinder_real_processing : (
CWE.LoggingOfExcessiveData
    (CWE.SecurityRecordingRuntime.handlingModel CWE.SecurityRecordingExamples.environment
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy))
    () ∧
  (CWE.SecurityRecordingRuntime.stream
          (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy)).length =
      12 ∧
    (CWE.SecurityRecordingRuntime.process 8
            (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy)).eventKeys =
        [0, 0] ∧
      (CWE.SecurityRecordingRuntime.process 8
            (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy)).remaining =
        CWE.SecurityRecordingExamples.fullRecord.tokens
) :=
CWE.SecurityRecordingExamples.excessive_public_cells_hinder_real_processing

theorem security_recording_independent_capacity_changes_excess_judgment : (
¬CWE.LoggingOfExcessiveData
    (CWE.SecurityRecordingRuntime.handlingModel
      (let __src := CWE.SecurityRecordingExamples.environment;
      { directory := __src.directory, expectedCredential := __src.expectedCredential, safeAction := __src.safeAction,
        importantFields := __src.importantFields, delivery := __src.delivery, requiredDetails := __src.requiredDetails,
        securityCritical := __src.securityCritical, canonicalRequired := __src.canonicalRequired,
        processingCapacity := 12, sensitive := __src.sensitive })
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy))
    ()
) :=
CWE.SecurityRecordingExamples.independent_capacity_changes_excess_judgment

theorem security_recording_public_excess_is_not_sensitive_logging : (
CWE.LoggingOfExcessiveData
    (CWE.SecurityRecordingRuntime.handlingModel CWE.SecurityRecordingExamples.environment
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy))
    () ∧
  ¬CWE.SensitiveInformationInLog
      (CWE.SecurityRecordingRuntime.insertionModel CWE.SecurityRecordingExamples.environment
        (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy))
      ()
) :=
CWE.SecurityRecordingExamples.public_excess_is_not_sensitive_logging

theorem security_recording_compact_sensitive_logging_is_not_excess : (
CWE.SensitiveInformationInLog
    (CWE.SecurityRecordingRuntime.insertionModel CWE.SecurityRecordingExamples.environment
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.leaky))
    () ∧
  CWE.SecurityRecordingRuntime.Safe CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.leaky)
) :=
CWE.SecurityRecordingExamples.compact_sensitive_logging_is_not_excess

theorem security_recording_partial_writer_failure_preserves_written_cells_and_unwritten_obligations : (
(CWE.SecurityRecordingExamples.output
        CWE.SecurityRecordingExamples.split (some 1)).events =
    [CWE.SecurityRecordingExamples.actual] ∧
  (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.split (some 1)).logs =
      [CWE.SecurityRecordingExamples.splitPrefix] ∧
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.split (some 1)).pending =
        [{ key := 0,
            tokens :=
              [CWE.SecurityRecordingRuntime.Token.event 0, CWE.SecurityRecordingRuntime.Token.verdict false] }] ∧
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.split (some 1)).failure =
          some CWE.SecurityRecordingRuntime.Failure.writerFull ∧
        (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.split (some 1)).trace.length = 3 ∧
          CWE.InsufficientLogging
            (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment
              (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.split (some 1)))
            ()
) :=
CWE.SecurityRecordingExamples.partial_writer_failure_preserves_written_cells_and_unwritten_obligations

theorem security_recording_duplicate_write_failure_is_not_missing_event_information : (
(CWE.SecurityRecordingExamples.output
        CWE.SecurityRecordingExamples.noisy (some 1)).failure =
    some CWE.SecurityRecordingRuntime.Failure.writerFull ∧
  ¬CWE.InsufficientLogging
      (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment
        (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.noisy (some 1)))
      ()
) :=
CWE.SecurityRecordingExamples.duplicate_write_failure_is_not_missing_event_information

theorem security_recording_prior_same_values_cannot_substitute_for_new_event : (
let first :=
  CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful;
let second :=
  CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingExamples.silent
    (some CWE.SecurityRecordingExamples.environment) CWE.SecurityRecordingExamples.request first;
CWE.OmissionOfSecurityRelevantInformation
    (CWE.SecurityRecordingRuntime.informationModel CWE.SecurityRecordingExamples.environment second) () ∧
  second.logs = [CWE.SecurityRecordingExamples.fullRecord] ∧ second.events.length = 2
) :=
CWE.SecurityRecordingExamples.prior_same_values_cannot_substitute_for_new_event

theorem security_recording_reporting_cannot_create_an_actual_record : (
let forged :=
  let __src := CWE.SecurityRecordingExamples.output CWE.SecurityRecordingExamples.silent;
  { events := __src.events, logs := __src.logs, display := __src.display, successfulWork := __src.successfulWork,
    processedRequests := __src.processedRequests, remainingWrites := __src.remainingWrites, pending := __src.pending,
    failure := __src.failure, trace := __src.trace, reportedWrites := 1 };
forged.logs = [] ∧
  forged.reportedWrites = 1 ∧
    CWE.InsufficientLogging (CWE.SecurityRecordingRuntime.loggingModel CWE.SecurityRecordingExamples.environment forged)
      ()
) :=
CWE.SecurityRecordingExamples.reporting_cannot_create_an_actual_record

theorem security_recording_unknown_context_input_writer_and_unsupported_are_explicit : (
(CWE.SecurityRecordingRuntime.evaluate
        CWE.SecurityRecordingRuntime.faithful none CWE.SecurityRecordingExamples.request
        (CWE.SecurityRecordingRuntime.initial (some 8))).failure =
    some CWE.SecurityRecordingRuntime.Failure.unknownEnvironment ∧
  (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
          (some CWE.SecurityRecordingExamples.environment) { occurrence := 778, input := none }
          (CWE.SecurityRecordingRuntime.initial (some 8))).failure =
      some CWE.SecurityRecordingRuntime.Failure.unknownInput ∧
    (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
            (some CWE.SecurityRecordingExamples.environment)
            { occurrence := 778, input := some CWE.SecurityRecordingRuntime.Input.unsupported }
            (CWE.SecurityRecordingRuntime.initial (some 8))).failure =
        some CWE.SecurityRecordingRuntime.Failure.unsupportedInput ∧
      (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful none).failure =
          some CWE.SecurityRecordingRuntime.Failure.unknownWriter ∧
        (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful none).events =
            [CWE.SecurityRecordingExamples.actual] ∧
          (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful none).logs = []
) :=
CWE.SecurityRecordingExamples.unknown_context_input_writer_and_unsupported_are_explicit

theorem security_recording_deny_all_does_not_establish_legitimate_availability : (
CWE.SecurityRecordingRuntime.Safe
    CWE.SecurityRecordingExamples.environment
    (CWE.SecurityRecordingExamples.deny (some CWE.SecurityRecordingExamples.environment)
      CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8))) ∧
  (CWE.SecurityRecordingExamples.deny (some CWE.SecurityRecordingExamples.environment)
          CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8))).processedRequests =
      0 ∧
    (CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful).processedRequests = 1
) :=
CWE.SecurityRecordingExamples.deny_all_does_not_establish_legitimate_availability

theorem security_recording_writer_error_preserves_prior_persisted_history : (
let previous :=
  let __src := CWE.SecurityRecordingExamples.output CWE.SecurityRecordingRuntime.faithful;
  { events := __src.events, logs := __src.logs, display := __src.display, successfulWork := __src.successfulWork,
    processedRequests := __src.processedRequests, remainingWrites := none, pending := __src.pending,
    failure := __src.failure, trace := __src.trace, reportedWrites := __src.reportedWrites };
let result :=
  CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful
    (some CWE.SecurityRecordingExamples.environment) CWE.SecurityRecordingExamples.request previous;
result.logs = [CWE.SecurityRecordingExamples.fullRecord] ∧
  result.events.length = 2 ∧
    result.failure = some CWE.SecurityRecordingRuntime.Failure.unknownWriter ∧
      result.trace.length = 4 ∧ result.reportedWrites = 1
) :=
CWE.SecurityRecordingExamples.writer_error_preserves_prior_persisted_history

theorem security_recording_first_error_and_all_partial_state_are_stable : (
∀
  (program : CWE.SecurityRecordingRuntime.Program) (available : Option CWE.SecurityRecordingRuntime.Environment)
  (requests : List CWE.SecurityRecordingRuntime.Request) (item : CWE.SecurityRecordingRuntime.Request)
  (state : CWE.SecurityRecordingRuntime.Machine) (reason : CWE.SecurityRecordingRuntime.Failure)
  (history : List CWE.SecurityRecordingRuntime.Audit),
  state.failure = some reason →
    CWE.SecurityRecordingRuntime.evaluate program available item state = state ∧
      CWE.SecurityRecordingRuntime.run (CWE.SecurityRecordingRuntime.evaluate program) available requests state =
          state ∧
        CWE.SecurityRecordingRuntime.execute (CWE.SecurityRecordingRuntime.evaluate program) available item state
            history =
          (state, history)
) :=
CWE.SecurityRecordingExamples.first_error_and_all_partial_state_are_stable

theorem security_recording_fresh_error_preserves_prior_audit : (
∀ (history : List CWE.SecurityRecordingRuntime.Audit),
  (CWE.SecurityRecordingRuntime.execute (CWE.SecurityRecordingRuntime.evaluate CWE.SecurityRecordingRuntime.faithful)
        none CWE.SecurityRecordingExamples.request (CWE.SecurityRecordingRuntime.initial (some 8)) history).snd =
    history ++
      [{ occurrence := 778,
          outcome :=
            { events := 0, records := 0, pending := 0,
              failure := some CWE.SecurityRecordingRuntime.Failure.unknownEnvironment } }]
) :=
CWE.SecurityRecordingExamples.fresh_error_preserves_prior_audit

theorem security_recording_every_fresh_execution_appends_exact_audit : (
∀
  (operation : CWE.SecurityRecordingRuntime.Operation) (available : Option CWE.SecurityRecordingRuntime.Environment)
  (item : CWE.SecurityRecordingRuntime.Request) (state : CWE.SecurityRecordingRuntime.Machine)
  (history : List CWE.SecurityRecordingRuntime.Audit),
  state.failure = none →
    CWE.SecurityRecordingRuntime.execute operation available item state history =
      (operation available item state,
        history ++
          [{ occurrence := item.occurrence,
              outcome := CWE.SecurityRecordingRuntime.summary (operation available item state) }])
) :=
CWE.SecurityRecordingExamples.every_fresh_execution_appends_exact_audit

end VulnologyTests.Proofs.SecurityRecordingExamples
