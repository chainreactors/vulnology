import VulnologyExamples.ServedFileExamples

namespace VulnologyTests.Proofs.ServedFileExamples

theorem served_file_selected_extension_comes_from_actual_bound_filename : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ {policy name selection}
    (actual : select policy name = .ok selection),
∃ filenameValue, filename policy name = .ok filenameValue ∧
      extension filenameValue = .ok selection.extension ∧
      binding policy selection.extension = .ok selection.binding
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.selected_extension_comes_from_actual_bound_filename

theorem served_file_web_selection_is_applicable_only_inside_actual_root : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ {policy store target name under selection}
    (actual : selectWeb policy store target name = .ok (under,selection)),
inside policy .web store target = .ok under ∧
      (under = false ∧ selection = none ∨
        ∃ selected, under = true ∧ selection = some selected ∧ select policy name = .ok selected)
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.web_selection_is_applicable_only_inside_actual_root

theorem served_file_actual_sensitive_ftp_placement_satisfies_220 : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (placement : Placement) (information : Nat)
    (recorded : Event.stored placement ∈ execution.result.state.trace)
    (file : isFile placement.resource = true)
    (contains : information ∈ placement.resource.artifact.values)
    (sensitive : FileInformationRuntime.knownSensitive execution.policy.files information = true)
    (ftp : placement.ftp = true) (access : placement.ftpAccess = some .available)
    (denied : FileInformationRuntime.decision (execution.actor,information)
      execution.policy.files.informationAuthorization = some false),
SensitiveFileUnderFtpRoot (ftpModel execution) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.actual_sensitive_ftp_placement_satisfies_220

theorem served_file_actual_unhandled_web_placement_satisfies_433 : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (placement : Placement) (selected : Selection)
    (recorded : Event.stored placement ∈ execution.result.state.trace)
    (file : isFile placement.resource = true)
    (web : placement.web = true) (choice : placement.selection = some selected)
    (parsed : selected.extension = placement.resource.extension)
    (unhandled : selected.binding = .unhandled),
UnparsedRawWebContentDelivery (webModel execution) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.actual_unhandled_web_placement_satisfies_433

theorem served_file_protected_check_requires_every_storage_event_permitted : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ {policy actor events}
    (checked : checkEvents true policy actor events = .ok ()),
events.all (permitted policy actor) = true
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_check_requires_every_storage_event_permitted

theorem served_file_protected_step_preserves_all_prior_permitted_events : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ {policy actor state command next}
    (prior : state.trace.all (permitted policy actor) = true)
    (actual : step true policy actor state command = .ok next),
next.trace.all (permitted policy actor) = true
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_step_preserves_all_prior_permitted_events

theorem served_file_protected_run_preserves_permitted_events : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (policy actor state commands)
    (prior : state.trace.all (permitted policy actor) = true),
(run true policy actor state commands).state.trace.all (permitted policy actor) = true
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_run_preserves_permitted_events

theorem served_file_protected_evaluation_preserves_permitted_events : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (request : Request) (policy : Policy) (actor : Nat)
    (policyBound : request.policy = some policy) (actorBound : request.actor = some actor),
(evaluate true request).state.trace.all (permitted policy actor) = true
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_evaluation_preserves_permitted_events

theorem served_file_protected_execution_preserves_permitted_events : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
execution.result.state.trace.all (permitted execution.policy execution.actor) = true
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_execution_preserves_permitted_events

theorem served_file_protected_execution_excludes_sensitive_ftp_storage : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ SensitiveFileUnderFtpRoot (ftpModel execution) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_execution_excludes_sensitive_ftp_storage

theorem served_file_protected_execution_excludes_unhandled_web_storage : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ UnparsedRawWebContentDelivery (webModel execution) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_execution_excludes_unhandled_web_storage

theorem served_file_protected_execution_excludes_both : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ SensitiveFileUnderFtpRoot (ftpModel execution) () ∧
    ¬ UnparsedRawWebContentDelivery (webModel execution) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.protected_execution_excludes_both

theorem served_file_first_error_retains_all_committed_effects_and_stops : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (protect policy actor state command rest reason)
    (failed : step protect policy actor state command = .error reason),
run protect policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.first_error_retains_all_committed_effects_and_stops

theorem served_file_every_result_appends_full_redacted_prior_history : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (operation request history),
(execute operation request history).2 =
      history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileRuntime.every_result_appends_full_redacted_prior_history

theorem served_file_ftp_storage_with_actual_file_authorization_alignment_is_552 : (
open CWE in ∀ {Run Artifact Information Root Actor : Type} {f : FtpRootInformation Run Artifact Information Root} {m : FileAccess Run Artifact Actor} {run}
    (weakness : SensitiveFileUnderFtpRoot f run)
    (fileAlignment : ∀ artifact, f.storage.file artifact → m.fileOrDirectory artifact)
    (accessAlignment : ∀ artifact information,
      f.content.SensitiveAt run artifact information → f.storage.underRoot run f.ftpRoot artifact →
      f.insufficientAccessControl run artifact information →
      ∃ actor, m.accessible run artifact actor ∧ m.authorization actor artifact = some false),
FilesOrDirectoriesAccessibleToUnauthorizedActors m run
) :=
open CWE in CWE.ftp_storage_with_actual_file_authorization_alignment_is_552

theorem served_file_unhandled_web_storage_with_sensitive_access_alignment_is_219 : (
open CWE in ∀ {Run Artifact Root Extension Information Actor : Type} {u : UnparsedWebStorage Run Artifact Root Extension}
    {w : WebRootInformation Run Artifact Information Actor} {run}
    (weakness : UnparsedRawWebContentDelivery u run)
    (samePlacement : ∀ artifact, u.storage.stored run artifact → w.files.placed run artifact)
    (sameRoot : ∀ artifact, u.storage.underRoot run u.webRoot artifact → w.underDocumentRoot run artifact)
    (accessAlignment : ∀ artifact, u.rawOrSupportingCode artifact →
      u.knownUnhandled run artifact (u.extension artifact) →
      ∃ information actor, w.files.content.SensitiveAt run artifact information ∧
        w.files.accessible run artifact actor ∧ w.files.informationAuthorization actor information = some false ∧
        w.insufficientAccessControl run artifact information),
SensitiveFileUnderWebRoot w run
) :=
open CWE in CWE.unhandled_web_storage_with_sensitive_access_alignment_is_219

theorem served_file_actual_sensitive_ftp_storage_is_220_without_a_read : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in SensitiveFileUnderFtpRoot (ftpModel ftpRun) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.actual_sensitive_ftp_storage_is_220_without_a_read

theorem served_file_actual_unhandled_code_under_web_root_is_433 : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in UnparsedRawWebContentDelivery (webModel webRun) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.actual_unhandled_code_under_web_root_is_433

theorem served_file_known_unhandled_with_deny_default_remains_433_after_delivery_failure : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in UnparsedRawWebContentDelivery (webModel deniedRun) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.known_unhandled_with_deny_default_remains_433_after_delivery_failure

theorem served_file_nonsensitive_raw_content_also_satisfies_433 : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in UnparsedRawWebContentDelivery (webModel publicRun) () ∧
    FileInformationRuntime.knownSensitive policy.files 42 = false
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.nonsensitive_raw_content_also_satisfies_433

theorem served_file_ftp_information_denial_does_not_invent_file_denial_for_552 : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (ftpAccessModel ftpRun) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.ftp_information_denial_does_not_invent_file_denial_for_552

theorem served_file_roots_are_independently_bound : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in inside policy .ftp store ⟨[11,21],⟨4,some 2,21,.data []⟩⟩ = .ok true ∧
    inside policy .web store ⟨[11,21],⟨4,some 2,21,.data []⟩⟩ = .ok false
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.roots_are_independently_bound

theorem served_file_extension_is_parsed_case_sensitively_from_the_actual_name : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (select policy 20).toOption = some ⟨.suffix "inc",.unhandled,.raw⟩ ∧
    (select handledPolicy 20).toOption = some ⟨.suffix "inc",.specific .preprocess,.processed⟩ ∧
    (select handledPolicy 23).toOption = some ⟨.suffix "INC",.unhandled,.raw⟩
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.extension_is_parsed_case_sensitively_from_the_actual_name

theorem served_file_unknown_catalog_is_not_raw_delivery : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with catalog := none} [.write [10,20] source])).outcome =
      .error .unknownCatalog
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.unknown_catalog_is_not_raw_delivery

theorem served_file_unclassified_extension_is_not_known_unhandled : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with catalog := some []} [.write [10,20] source])).outcome =
      .error .unclassifiedExtension
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.unclassified_extension_is_not_known_unhandled

theorem served_file_unknown_default_is_not_an_explicit_raw_default : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with default := none} [.write [10,20] source])).outcome =
      .error .unknownDefault
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.unknown_default_is_not_an_explicit_raw_default

theorem served_file_raw_delivery_and_preprocessing_produce_different_actual_results : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in FileInformationRuntime.Event.read 7 ⟨[10,20],source,[777,42]⟩ ∈
      (evaluate false rawRequest).state.files.trace ∧
    FileInformationRuntime.Event.executed 7 [10,20] [42] ∈
      (evaluate false processedRequest).state.files.trace
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.raw_delivery_and_preprocessing_produce_different_actual_results

theorem served_file_deny_default_preserves_the_actual_prior_placement_and_open : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false deniedRequest).outcome = .error .defaultDenied ∧
    (FileInformationRuntime.nodeById (evaluate false deniedRequest).state.files.store 3).toOption =
      some ⟨3,some 1,20,source⟩ ∧
    (evaluate false deniedRequest).state.files.handles = [⟨1,[10,20],3⟩]
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.deny_default_preserves_the_actual_prior_placement_and_open

theorem served_file_ftp_guard_and_web_guard_are_distinct : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate true ftpRequest).outcome = .error .unsafeFtpStorage ∧
    (evaluate true webRequest).outcome = .error .unhandledWebStorage ∧
    (evaluate true processedRequest).outcome = .done
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.ftp_guard_and_web_guard_are_distinct

theorem served_file_ftp_only_operation_needs_no_web_catalog_or_default : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate true ftpOnlyRequest).outcome = .done ∧
    FileInformationRuntime.Event.read 7 ⟨[11,21],.data [42],[42]⟩ ∈
      (evaluate true ftpOnlyRequest).state.files.trace
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.ftp_only_operation_needs_no_web_catalog_or_default

theorem served_file_ftp_read_does_not_consult_even_unknown_web_root : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate true (request {ftpOnlyPolicy with roots := fun host =>
      match host with | .ftp => some (some [11]) | .web => none}
      [.open .ftp [11,21] 1,.serve .ftp 1 4])).outcome = .done
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.ftp_read_does_not_consult_even_unknown_web_root

theorem served_file_private_ftp_storage_is_available_without_exposure : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate true privateFtpRequest).outcome = .done ∧
    ¬ SensitiveFileUnderFtpRoot (ftpModel privateFtpRun) ()
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.private_ftp_storage_is_available_without_exposure

theorem served_file_execution_budget_failure_retains_prior_real_source_and_handle : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false partialRequest).outcome = .error (.file .executionBudget) ∧
    (FileInformationRuntime.nodeById (evaluate false partialRequest).state.files.store 3).toOption =
      some ⟨3,some 1,20,source⟩ ∧
    (evaluate false partialRequest).state.files.handles = [⟨1,[10,20],3⟩]
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.execution_budget_failure_retains_prior_real_source_and_handle

theorem served_file_ambiguous_extension_is_not_known_unhandled : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with catalog := some [(.suffix "inc",.unhandled),(.suffix "inc",.unhandled)]}
      [.write [10,20] source])).outcome =
      .error .ambiguousExtension
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.ambiguous_extension_is_not_known_unhandled

theorem served_file_duplicate_filename_binding_is_a_retained_error : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with names := [(20,"app.inc"),(20,"app.inc")]}
      [.write [10,20] source])).outcome = .error .ambiguousName
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.duplicate_filename_binding_is_a_retained_error

theorem served_file_invalid_filename_and_empty_suffix_are_errors : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with names := [(20,"nested/app.inc")]}
      [.write [10,20] source])).outcome = .error .invalidName ∧
    (evaluate false (request {policy with names := [(20,"app.")]}
      [.write [10,20] source])).outcome = .error .invalidExtension
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.invalid_filename_and_empty_suffix_are_errors

theorem served_file_actual_absence_of_extension_is_not_unknown_metadata : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (select {policy with names := [(20,"README")]} 20).toOption =
      some ⟨.absent,.specific .raw,.raw⟩
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.actual_absence_of_extension_is_not_unknown_metadata

theorem served_file_unknown_host_root_is_not_a_disabled_root : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request {policy with roots := fun host =>
      match host with | .ftp => none | .web => some (some [10])}
      [.write [11,21] (.data [777])])).outcome = .error (.unknownRoot .ftp)
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.unknown_host_root_is_not_a_disabled_root

theorem served_file_actual_outside_ftp_root_cannot_be_served_through_ftp : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request policy [.open .ftp [10,20] 1])).outcome = .error (.outsideRoot .ftp)
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.actual_outside_ftp_root_cannot_be_served_through_ftp

theorem served_file_actual_denial_is_distinct_from_unknown_service_capabilities : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false (request privateFtpPolicy
      [.write [11,21] (.data [777]),.open .ftp [11,21] 1,.serve .ftp 1 4])).outcome = .error (.file .denied) ∧
    (evaluate false (request {policy with serviceCapabilities := []}
      [.open .ftp [11,21] 1])).outcome = .error (.file .unknownPermission)
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.actual_denial_is_distinct_from_unknown_service_capabilities

theorem served_file_protection_preserves_all_finite_legal_scenarios : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in ∀ (scenario : Legal),
(evaluate true (legalRequest scenario)).outcome = .done
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.protection_preserves_all_finite_legal_scenarios

theorem served_file_deny_default_audit_retains_storage_selection_before_failure : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (summarize (evaluate false deniedRequest)).events =
      [.file (.placed (.blocked .sourceProtected)),
       .stored false true none (some (.unhandled,.denied)),.file .opened,.failed .defaultDenied]
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.deny_default_audit_retains_storage_selection_before_failure

theorem served_file_delivery_failure_keeps_the_entire_previous_audit : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (execute (evaluate false) deniedRequest [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩]).2 =
      [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩,
       ⟨deniedRequest.occurrence,summarize (evaluate false deniedRequest)⟩]
) :=
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in CWE.ServedFileExamples.delivery_failure_keeps_the_entire_previous_audit

end VulnologyTests.Proofs.ServedFileExamples
