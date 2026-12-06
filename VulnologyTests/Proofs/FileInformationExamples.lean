import VulnologyExamples.FileInformationExamples

namespace VulnologyTests.Proofs.FileInformationExamples

theorem file_information_accessible_file_with_read_exposes_information : (
open CWE in ∀ {Run Artifact Information Actor : Type} {m : FileInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInAccessibleFile m run)
    (read : ∀ artifact information actor,
      m.content.SensitiveAt run artifact information → m.placed run artifact →
      m.accessible run artifact actor → m.obtained run artifact actor information),
ExposureOfSensitiveInformation m.exposure run
) :=
open CWE in CWE.accessible_file_with_read_exposes_information

theorem file_information_include_with_private_intent_is_source : (
open CWE in ∀ {Run Artifact Information Actor : Type} {m : SourceInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInInclude m run)
    (privateIntent : ∀ actor artifact, m.source artifact →
      m.providesSource run artifact actor → m.intendedSourceAccess actor artifact = some false),
SensitiveInformationInSource m run
) :=
open CWE in CWE.include_with_private_intent_is_source

theorem file_information_source_with_placement_and_permissions_is_accessible_file : (
open CWE in ∀ {Run Artifact Information Actor : Type} {m : SourceInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInSource m run)
    (placement : ∀ artifact actor, m.source artifact → m.providesSource run artifact actor →
      m.files.placed run artifact ∧ m.files.accessible run artifact actor ∧
      m.files.containerAuthorization actor artifact = some true)
    (unauthorized : ∀ artifact information actor,
      m.files.content.SensitiveAt run artifact information →
      m.providesSource run artifact actor → m.files.informationAuthorization actor information = some false),
SensitiveInformationInAccessibleFile m.files run
) :=
open CWE in CWE.source_with_placement_and_permissions_is_accessible_file

theorem file_information_no_sensitive_file_content_excludes_all : (
open CWE in ∀ {Run Artifact Information Actor : Type} {m : SourceInformation Run Artifact Information Actor}
    {w : WebRootInformation Run Artifact Information Actor} {run}
    (same : w.files = m.files)
    (clean : ∀ artifact information, ¬ m.files.content.SensitiveAt run artifact information),
¬ SensitiveInformationInAccessibleFile m.files run ∧
    ¬ SensitiveInformationInSource m run ∧ ¬ SensitiveInformationInInclude m run ∧
    ¬ SensitiveFileUnderWebRoot w run
) :=
open CWE in CWE.no_sensitive_file_content_excludes_all

theorem file_information_validated_values_have_explicit_approvals : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {policy actor values}
    (validated : validateValues policy actor values = .ok ()),
∀ value ∈ values, ∃ sensitive authorized,
      unique .unknownInformation .ambiguousInformation value policy.sensitivity = .ok sensitive ∧
      unique .unknownAuthorization .ambiguousAuthorization (actor,value) policy.informationAuthorization = .ok authorized
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.validated_values_have_explicit_approvals

theorem file_information_known_public_is_not_sensitive : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {policy : Policy} {value : Nat}
    (public : knownPublic policy value = true),
knownSensitive policy value = false
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.known_public_is_not_sensitive

theorem file_information_approved_information_is_never_projected_as_denied : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {Key : Type} [BEq Key]
    {entries : List (Key × Bool)} {key : Key}
    (approved : ∀ entry ∈ entries, entry.2 = true),
decision key entries ≠ some false
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.approved_information_is_never_projected_as_denied

theorem file_information_step_appends_actual_events : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {scrub policy actor state command next}
    (actual : step scrub policy actor state command = .ok next),
∃ events, next.trace = state.trace ++ events
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.step_appends_actual_events

theorem file_information_repaired_step_preserves_public : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {policy actor state command next}
    (prior : state.trace.all (eventPublic policy) = true)
    (actual : step true policy actor state command = .ok next),
next.trace.all (eventPublic policy) = true
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.repaired_step_preserves_public

theorem file_information_each_step_commits_only_validated_artifacts : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {scrub policy actor state command next}
    (actual : step scrub policy actor state command = .ok next),
∃ events, next.trace = state.trace ++ events ∧ validateEvents policy actor events = .ok ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.each_step_commits_only_validated_artifacts

theorem file_information_produced_artifact_is_actual_artifact : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {execution : Execution} {artifact target}
    (only : execution.result.state.trace.all (fun event => onlyArtifact event target) = true)
    (produced : (contentModel execution).produced () artifact),
artifact = target
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.produced_artifact_is_actual_artifact

theorem file_information_accessible_actor_is_bound_actor : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ {execution artifact actor}
    (access : accessible execution artifact actor = true),
actor = execution.actor
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.accessible_actor_is_bound_actor

theorem file_information_repaired_run_preserves_public : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (policy actor state commands)
    (prior : state.trace.all (eventPublic policy) = true),
(run true policy actor state commands).state.trace.all (eventPublic policy) = true
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.repaired_run_preserves_public

theorem file_information_repaired_evaluation_preserves_public : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (request : Request) (policy : Policy)
    (bound : request.policy = some policy),
(evaluate true request).state.trace.all (eventPublic policy) = true
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.repaired_evaluation_preserves_public

theorem file_information_repaired_execution_has_no_sensitive_content : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (execution : Execution)
    (repaired : execution.scrub = true),
∀ artifact information, ¬ (contentModel execution).SensitiveAt () artifact information
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.repaired_execution_has_no_sensitive_content

theorem file_information_repaired_execution_excludes_all : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (execution : Execution)
    (repaired : execution.scrub = true),
¬ SensitiveInformationInAccessibleFile (fileModel execution) () ∧
    ¬ SensitiveInformationInSource (sourceModel execution) () ∧
    ¬ SensitiveInformationInInclude (sourceModel execution) () ∧
    ¬ SensitiveFileUnderWebRoot (webModel execution) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.repaired_execution_excludes_all

theorem file_information_first_error_stops_and_keeps_prior_state : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (scrub policy actor state command rest reason)
    (failed : step scrub policy actor state command = .error reason),
run scrub policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]}, .error reason⟩
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.first_error_stops_and_keeps_prior_state

theorem file_information_every_result_retains_full_redacted_history : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (operation request history),
(execute operation request history).2 =
      history ++ [⟨request.occurrence, summarize (operation request)⟩]
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationRuntime.every_result_retains_full_redacted_history

theorem file_information_file_538 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInAccessibleFile (fileModel fileRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.file_538

theorem file_information_source_540 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInSource (sourceModel includeRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.source_540

theorem file_information_include_541 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInInclude (sourceModel includeRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.include_541

theorem file_information_webroot_219 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveFileUnderWebRoot (webModel fileRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.webroot_219

theorem file_information_directory_names_are_real_information : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInAccessibleFile (fileModel directoryRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.directory_names_are_real_information

theorem file_information_actual_read_exposes_same_information : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ExposureOfSensitiveInformation (fileModel fileRun).exposure ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.actual_read_exposes_same_information

theorem file_information_placement_and_source_access_do_not_require_read : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInSource (sourceModel noReadRun) () ∧
    SensitiveInformationInInclude (sourceModel noReadRun) () ∧
    SensitiveFileUnderWebRoot (webModel noReadRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.placement_and_source_access_do_not_require_read

theorem file_information_no_read_means_no_actual_exposure : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ¬ ExposureOfSensitiveInformation (fileModel noReadRun).exposure ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.no_read_means_no_actual_exposure

theorem file_information_alias_and_document_root_use_actual_tree : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (resolve policy store [99]).toOption = some ⟨[10,20],⟨2,some 1,20,.data []⟩⟩ ∧
    underRoot policy store ⟨[11,20],⟨5,some 4,20,.data []⟩⟩ = .ok false ∧
    (evaluate false aliasRequest).outcome = .done
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.alias_and_document_root_use_actual_tree

theorem file_information_first_error_preserves_writes_reads_and_stops_later_write : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in partialRun.result.outcome = .error .unknownHandle ∧
    (nodeById partialRun.result.state.store 2).toOption = some ⟨2,some 1,20,.data [777,42]⟩ ∧
    partialRun.result.state.trace.getLast? = some (.failed .unknownHandle) ∧
    wasRead partialRun.result.state.trace fileArtifact 7 = true ∧
    partialRun.result.state.trace.length = 4
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.first_error_preserves_writes_reads_and_stops_later_write

theorem file_information_repaired_all_finite_legal_scenarios_available : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ∀ (scenario : Legal),
(evaluate true (legalRequest scenario)).outcome = .done
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.repaired_all_finite_legal_scenarios_available

theorem file_information_repaired_really_changes_stored_and_returned_contents : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (nodeById (evaluate true fileRequest).state.store 2).toOption = some ⟨2,some 1,20,.data [42]⟩ ∧
    wasRead (evaluate true fileRequest).state.trace ⟨[10,20],.data [42],[42]⟩ 7 = true
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.repaired_really_changes_stored_and_returned_contents

theorem file_information_repaired_preexisting_secret_read_is_rejected : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate true existingRequest).outcome = .error .sensitiveOutput
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.repaired_preexisting_secret_read_is_rejected

theorem file_information_public_source_intent_excludes_540_but_not_541 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ¬ SensitiveInformationInSource (sourceModel publicIntentRun) () ∧
    SensitiveInformationInInclude (sourceModel publicIntentRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.public_source_intent_excludes_540_but_not_541

theorem file_information_authorization_of_information_excludes_538_and_219_but_not_540 : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ¬ SensitiveInformationInAccessibleFile (fileModel authorizedRun) () ∧
    ¬ SensitiveFileUnderWebRoot (webModel authorizedRun) () ∧
    SensitiveInformationInSource (sourceModel authorizedRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.authorization_of_information_excludes_538_and_219_but_not_540

theorem file_information_container_denial_does_not_automatically_authorize_information : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ¬ SensitiveInformationInAccessibleFile (fileModel containerDeniedRun) () ∧
    SensitiveFileUnderWebRoot (webModel containerDeniedRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.container_denial_does_not_automatically_authorize_information

theorem file_information_outside_tree_excludes_219_while_file_access_remains : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ¬ SensitiveFileUnderWebRoot (webModel outsideRun) () ∧
    SensitiveInformationInAccessibleFile (fileModel outsideRun) ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.outside_tree_excludes_219_while_file_access_remains

theorem file_information_protected_handler_blocks_raw_source_and_preserves_placement : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in protectedRun.result.outcome = .error .sourceProtected ∧
    wasPlaced protectedRun.result.state.trace sourceArtifact = true ∧
    accessible protectedRun sourceArtifact 7 = false ∧
    wasRead protectedRun.result.state.trace sourceArtifact 7 = false
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.protected_handler_blocks_raw_source_and_preserves_placement

theorem file_information_actual_execution_output_is_not_raw_source_access : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in handledRun.result.outcome = .done ∧
    handledRun.result.state.trace.contains (.executed 7 [10,22] [42]) = true ∧
    accessible handledRun sourceArtifact 7 = false ∧
    wasRead handledRun.result.state.trace sourceArtifact 7 = false
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.actual_execution_output_is_not_raw_source_access

theorem file_information_execution_budget_failure_commits_no_buffer_and_preserves_prior_commands : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate false {handledRequest with commands := handledRequest.commands.dropLast ++ [.execute 0 0]}).outcome = .error .executionBudget ∧
    (evaluate false {handledRequest with commands := handledRequest.commands.dropLast ++ [.execute 0 0]}).state.trace.map summarizeEvent =
      [.placed (.blocked .sourceProtected),.included,.opened,.failed .executionBudget]
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.execution_budget_failure_commits_no_buffer_and_preserves_prior_commands

theorem file_information_preexisting_source_access_is_not_a_new_placement : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInSource (sourceModel existingRun) () ∧
    wasPlaced existingRun.result.state.trace sourceArtifact = false
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.preexisting_source_access_is_not_a_new_placement

theorem file_information_all_unknown_and_ambiguous_evidence_is_explicit : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in metadataFailures.all (fun entry => decide ((evaluate false entry.1).outcome = .error entry.2)) = true
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.all_unknown_and_ambiguous_evidence_is_explicit

theorem file_information_missing_path_is_not_an_empty_file : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate false (request [.write [10,23] (.data [42])])).outcome = .error .unknownPath
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.missing_path_is_not_an_empty_file

theorem file_information_known_denial_is_retained_as_exact_failed_operation : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate false {fileRequest with policy := some {policy with writable := paths.map fun path => (path,false)}}).state.trace =
      [.failed .denied]
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in CWE.FileInformationExamples.known_denial_is_retained_as_exact_failed_operation

theorem case_538_accessible_file_without_read : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in SensitiveInformationInAccessibleFile (fileModel noReadRun) () ∧ ¬ ExposureOfSensitiveInformation (fileModel noReadRun).exposure ()
) :=
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in ⟨⟨sourceArtifact, 777, 7, by file_information_decide⟩, no_read_means_no_actual_exposure⟩

end VulnologyTests.Proofs.FileInformationExamples
