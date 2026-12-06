import VulnologyExamples.FileAccessExamples

namespace VulnologyTests.Proofs.FileAccessExamples

theorem file_access_denied_index_with_container_alignment_is_unauthorized_access : (
open CWE in ∀ {Run Resource Actor : Type} {m : DirectoryListing Run Resource Actor} {run}
    (weakness : InformationExposureThroughDirectoryListing m run)
    (actualAccess : ∀ directory actor resources, m.directory directory →
      m.providedIndex run directory actor resources →
      m.files.fileOrDirectory directory ∧ m.files.accessible run directory actor)
    (alignment : ∀ directory actor resources,
      m.providedIndex run directory actor resources →
      m.listingIntent actor directory = some false →
      m.files.authorization actor directory = some false),
FilesOrDirectoriesAccessibleToUnauthorizedActors m.files run
) :=
open CWE in CWE.denied_index_with_container_alignment_is_unauthorized_access

theorem file_access_children_are_exact_same_version_structural_resources : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (directory resource : Resource),
resource ∈ children directory ↔ directlyInside directory resource
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.children_are_exact_same_version_structural_resources

theorem file_access_provided_index_is_complete : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {execution directory actor resources}
    (provided : (listingModel execution).providedIndex () directory actor resources),
(listingModel execution).CompleteIndex directory resources
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.provided_index_is_complete

theorem file_access_access_actor_is_bound : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {execution resource actor}
    (actual : (fileModel execution).accessible () resource actor),
actor = execution.actor
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.access_actor_is_bound

theorem file_access_approved_container_table_never_projects_as_denied : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {policy : Policy} {resource actor}
    (approved : ∀ entry ∈ policy.files.containerAuthorization, entry.2 = true),
(approval policy (.accessible resource actor)).toOption ≠ some false
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.approved_container_table_never_projects_as_denied

theorem file_access_approved_listing_table_never_projects_as_denied : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {policy : Policy} {resource actor resources}
    (approved : ∀ entry ∈ policy.listingIntent, entry.2 = true),
(approval policy (.indexed resource actor resources)).toOption ≠ some false
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.approved_listing_table_never_projects_as_denied

theorem file_access_check_event_requires_explicit_approval : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {policy event}
    (checked : checkEvent true policy event = .ok ()),
allowed policy event = true
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.check_event_requires_explicit_approval

theorem file_access_check_events_requires_every_explicit_approval : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {policy events}
    (checked : checkEvents true policy events = .ok ()),
events.all (allowed policy) = true
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.check_events_requires_every_explicit_approval

theorem file_access_protected_step_retains_approved_prior_events : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ {policy actor state command next}
    (prior : state.trace.all (allowed policy) = true)
    (actual : step true policy actor state command = .ok next),
next.trace.all (allowed policy) = true
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_step_retains_approved_prior_events

theorem file_access_protected_run_retains_approved_events : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (policy actor state commands)
    (prior : state.trace.all (allowed policy) = true),
(run true policy actor state commands).state.trace.all (allowed policy) = true
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_run_retains_approved_events

theorem file_access_protected_evaluation_retains_approved_events : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (request : Request) (policy : Policy)
    (bound : request.policy = some policy),
(evaluate true request).state.trace.all (allowed policy) = true
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_evaluation_retains_approved_events

theorem file_access_protected_execution_excludes_unauthorized_file_access : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel execution) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_execution_excludes_unauthorized_file_access

theorem file_access_protected_execution_excludes_inappropriate_complete_index : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ InformationExposureThroughDirectoryListing (listingModel execution) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_execution_excludes_inappropriate_complete_index

theorem file_access_protected_execution_excludes_both : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel execution) () ∧
    ¬ InformationExposureThroughDirectoryListing (listingModel execution) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.protected_execution_excludes_both

theorem file_access_first_error_preserves_committed_state_and_stops : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (protect policy actor state command rest reason)
    (failed : step protect policy actor state command = .error reason),
run protect policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.first_error_preserves_committed_state_and_stops

theorem file_access_every_result_appends_full_redacted_history : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (operation request history),
(execute operation request history).2 =
      history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessRuntime.every_result_appends_full_redacted_history

theorem file_access_webroot_with_actual_file_authorization_alignment_is_unauthorized_access : (
open CWE in ∀ {Run Resource Information Actor : Type} {w : WebRootInformation Run Resource Information Actor}
    {m : FileAccess Run Resource Actor} {run}
    (weakness : SensitiveFileUnderWebRoot w run)
    (realFile : ∀ resource, w.files.placed run resource → m.fileOrDirectory resource)
    (sameAccess : ∀ resource actor,
      w.files.accessible run resource actor → m.accessible run resource actor)
    (alignment : ∀ resource information,
      w.files.content.SensitiveAt run resource information →
      w.insufficientAccessControl run resource information →
      ∃ actor, w.files.accessible run resource actor ∧
        m.authorization actor resource = some false),
FilesOrDirectoriesAccessibleToUnauthorizedActors m run
) :=
open CWE in CWE.webroot_with_actual_file_authorization_alignment_is_unauthorized_access

theorem file_access_file_node_is_actual_store_member : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (version : Nat),
(fileResource version).node ∈ (fileResource version).snapshot
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.file_node_is_actual_store_member

theorem file_access_directory_node_is_actual_store_member : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (version : Nat),
(directoryResource version).node ∈ (directoryResource version).snapshot
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.directory_node_is_actual_store_member

theorem file_access_public_file_is_really_accessible_to_denied_actor : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel fileRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.public_file_is_really_accessible_to_denied_actor

theorem file_access_public_contents_do_not_prevent_552 : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in FileInformationRuntime.knownSensitive deniedFilePolicy.files 42 = false ∧
    FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel fileRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.public_contents_do_not_prevent_552

theorem file_access_listing_is_actual_complete_resource_index : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (listingModel listingRun).providedIndex () (directoryResource 2) 7 (children (directoryResource 2)) ∧
    (listingModel listingRun).CompleteIndex (directoryResource 2) (children (directoryResource 2))
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.listing_is_actual_complete_resource_index

theorem file_access_disallowed_index_of_public_resources_is_548 : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in InformationExposureThroughDirectoryListing (listingModel listingRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.disallowed_index_of_public_resources_is_548

theorem file_access_allowed_container_but_disallowed_listing_is_not_552 : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel listingRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.allowed_container_but_disallowed_listing_is_not_552

theorem file_access_directory_access_and_index_can_both_be_unauthorized : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel directoryRun) () ∧
    InformationExposureThroughDirectoryListing (listingModel directoryRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.directory_access_and_index_can_both_be_unauthorized

theorem file_access_public_index_includes_every_actual_child_resource : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in children (directoryResource 2) =
      [fileResource 2,⟨2,store,[10,21],⟨3,some 1,21,.source [.binding 42]⟩⟩]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.public_index_includes_every_actual_child_resource

theorem file_access_disallowed_actual_empty_index_is_still_complete : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in InformationExposureThroughDirectoryListing (listingModel emptyRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.disallowed_actual_empty_index_is_still_complete

theorem file_access_file_access_permission_does_not_change_index_intent : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ InformationExposureThroughDirectoryListing (listingModel fileRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.file_access_permission_does_not_change_index_intent

theorem file_access_open_is_actual_access_without_a_completed_read : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in FilesOrDirectoriesAccessibleToUnauthorizedActors
      (fileModel (execution false deniedFilePolicy [.open [10,20] 1])) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.open_is_actual_access_without_a_completed_read

theorem file_access_unknown_container_authorization_is_error_not_denial : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false (request {policy with files := {policy.files with containerAuthorization := []}}
      [.open [10,20] 1])).outcome = .error (.file .unknownAuthorization) ∧
    (approval {policy with files := {policy.files with containerAuthorization := []}}
      (.accessible (fileResource 1) 7)).toOption = none
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.unknown_container_authorization_is_error_not_denial

theorem file_access_unknown_listing_intent_is_error_not_denial : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false (request {policy with listingIntent := []} [.open [10] 1,.list 1])).outcome =
      .error .unknownListingIntent ∧
    (approval {policy with listingIntent := []} (.indexed (directoryResource 2) 7 [])).toOption = none
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.unknown_listing_intent_is_error_not_denial

theorem file_access_duplicate_listing_intent_is_ambiguous_even_when_equal : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false (request {policy with listingIntent := [((7,[10]),true),((7,[10]),true)]}
      [.open [10] 1,.list 1])).outcome = .error .ambiguousListingIntent
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.duplicate_listing_intent_is_ambiguous_even_when_equal

theorem file_access_unknown_actor_is_retained_as_typed_error : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false {fileRequest with actor := none}).outcome = .error (.file .unknownActor)
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.unknown_actor_is_retained_as_typed_error

theorem file_access_missing_alias_binding_is_error_not_direct_resolution : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false (request {policy with files := {policy.files with routes := []}}
      [.open [10,20] 1])).outcome = .error (.file .unknownAlias)
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.missing_alias_binding_is_error_not_direct_resolution

theorem file_access_denied_container_without_actual_access_is_not_552 : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel blockedRun) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.denied_container_without_actual_access_is_not_552

theorem file_access_failed_listing_never_commits_a_partial_index : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in summarize (evaluate false (request
      {deniedListingPolicy with files := {policy.files with sensitivity := [(20,false)]}}
      [.open [10] 1,.list 1])) =
      ⟨.error (.file .unknownInformation),[.file .opened,.accessible,.failed (.file .unknownInformation)]⟩
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.failed_listing_never_commits_a_partial_index

theorem file_access_protection_blocks_unapproved_open_without_committing_handle : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate true fileRequest).outcome = .error .containerDenied ∧
    (evaluate true fileRequest).state.files.handles = []
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.protection_blocks_unapproved_open_without_committing_handle

theorem file_access_authorized_container_listing_requires_its_own_approval : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate true listingRequest).outcome = .error .listingDenied ∧
    (evaluate true listingRequest).state.files.handles = [⟨1,[10],1⟩] ∧
    (evaluate true (request deniedListingPolicy [.open [10,20] 1,.read 1])).outcome = .done
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.authorized_container_listing_requires_its_own_approval

theorem file_access_first_approval_error_preserves_actual_write_and_open_and_stops : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate true partialRequest).outcome = .error .listingDenied ∧
    (FileInformationRuntime.nodeById (evaluate true partialRequest).state.files.store 2).toOption =
      some ⟨2,some 1,20,.data [43]⟩ ∧
    (evaluate true partialRequest).state.files.handles = [⟨1,[10],1⟩] ∧
    (evaluate true partialRequest).state.version = 2
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.first_approval_error_preserves_actual_write_and_open_and_stops

theorem file_access_ordinary_interpreter_error_preserves_prior_effects : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (evaluate false ordinaryPartialRequest).outcome = .error (.file .notDirectory) ∧
    (FileInformationRuntime.nodeById (evaluate false ordinaryPartialRequest).state.files.store 2).toOption =
      some ⟨2,some 1,20,.data [43]⟩ ∧
    (evaluate false ordinaryPartialRequest).state.files.handles = [⟨1,[10,20],2⟩]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.ordinary_interpreter_error_preserves_prior_effects

theorem file_access_same_path_different_version_is_not_the_same_resource : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in fileResource 1 ≠ fileResource 2 ∧
    ¬ directlyInside (directoryResource 2) (fileResource 1)
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.same_path_different_version_is_not_the_same_resource

theorem file_access_another_actor_cannot_borrow_access_observation : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ (fileModel fileRun).accessible () (fileResource 1) 8
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.another_actor_cannot_borrow_access_observation

theorem file_access_partial_or_fabricated_index_is_not_a_complete_index : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ (listingModel listingRun).CompleteIndex (directoryResource 2) []
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.partial_or_fabricated_index_is_not_a_complete_index

theorem file_access_approved_listing_is_not_inappropriate : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ¬ InformationExposureThroughDirectoryListing
      (listingModel (execution true policy [.open [10] 1,.list 1])) ()
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.approved_listing_is_not_inappropriate

theorem file_access_protection_completes_all_finite_legal_scenarios : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in ∀ (scenario : Legal),
(evaluate true (legalRequest scenario)).outcome = .done
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.protection_completes_all_finite_legal_scenarios

theorem file_access_creation_changes_the_real_complete_index : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in Event.indexed createdDirectory 7 (children createdDirectory) ∈
      (evaluate true (legalRequest .createList)).state.trace ∧
    (children createdDirectory).map (fun resource => resource.node.name) = [20,21,22]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.creation_changes_the_real_complete_index

theorem file_access_actual_listing_audit_retains_ordered_redacted_events : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (summarize (evaluate true listingRequest)).events =
      [.file .opened,.accessible,.failed .listingDenied]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.actual_listing_audit_retains_ordered_redacted_events

theorem file_access_first_error_keeps_every_previous_audit : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in (execute (evaluate true) partialRequest [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩]).2 =
      [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩,
       ⟨partialRequest.occurrence,summarize (evaluate true partialRequest)⟩]
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in CWE.FileAccessExamples.first_error_keeps_every_previous_audit

end VulnologyTests.Proofs.FileAccessExamples
