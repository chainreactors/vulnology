import Vulnology.CWE.FileAccessInterpretation
import Vulnology.Mod.FileInformationRuntime

namespace CWE.FileAccessRuntime

theorem children_are_exact_same_version_structural_resources (directory resource : Resource) :
    resource ∈ children directory ↔ directlyInside directory resource := by
  constructor
  · intro member
    rcases List.mem_map.mp member with ⟨node,member,same⟩
    rcases List.mem_filter.mp member with ⟨stored,parent⟩
    cases same
    exact ⟨rfl,rfl,stored,beq_iff_eq.mp parent,rfl⟩
  · rcases resource with ⟨version,snapshot,path,node⟩
    rintro ⟨sameVersion,sameStore,stored,parent,samePath⟩
    simp only at sameVersion sameStore stored parent samePath
    subst version; subst snapshot; subst path
    exact List.mem_map.mpr ⟨node,List.mem_filter.mpr ⟨stored,beq_iff_eq.mpr parent⟩,rfl⟩

theorem provided_index_is_complete {execution directory actor resources}
    (provided : (listingModel execution).providedIndex () directory actor resources) :
    (listingModel execution).CompleteIndex directory resources := by
  rcases provided with ⟨_,_,same⟩
  subst resources
  exact children_are_exact_same_version_structural_resources directory

theorem access_actor_is_bound {execution resource actor}
    (actual : (fileModel execution).accessible () resource actor) :
    actor = execution.actor := actual.1

theorem approved_container_table_never_projects_as_denied {policy : Policy} {resource actor}
    (approved : ∀ entry ∈ policy.files.containerAuthorization, entry.2 = true) :
    (approval policy (.accessible resource actor)).toOption ≠ some false := by
  cases query : FileInformationRuntime.unique .unknownAuthorization .ambiguousAuthorization
      (actor,resource.path) policy.files.containerAuthorization with
  | error reason => simp [approval,query,fromFile,Except.mapError,Except.toOption]
  | ok value =>
      have same : value = true := CheckedInput.lookupUnique_preserves_values approved query
      simp [approval,query,same,fromFile,Except.mapError,Except.toOption]

theorem approved_listing_table_never_projects_as_denied {policy : Policy} {resource actor resources}
    (approved : ∀ entry ∈ policy.listingIntent, entry.2 = true) :
    (approval policy (.indexed resource actor resources)).toOption ≠ some false := by
  cases query : CheckedInput.lookupUnique Failure.unknownListingIntent .ambiguousListingIntent
      (actor,resource.path) policy.listingIntent with
  | error reason => simp [approval,query,Except.toOption]
  | ok value =>
      have same : value = true := CheckedInput.lookupUnique_preserves_values approved query
      simp [approval,query,same,Except.toOption]

theorem check_event_requires_explicit_approval {policy event}
    (checked : checkEvent true policy event = .ok ()) :
    allowed policy event = true := by
  cases actual : approval policy event with
  | error reason => simp [checkEvent,actual,bind,Except.bind,pure,Except.pure] at checked
  | ok approved => cases approved <;> simp_all [checkEvent,allowed,bind,Except.bind,pure,Except.pure,Except.toOption]

theorem check_events_requires_every_explicit_approval {policy events}
    (checked : checkEvents true policy events = .ok ()) :
    events.all (allowed policy) = true := by
  induction events with
  | nil => rfl
  | cons first rest ih =>
      cases firstCheck : checkEvent true policy first with
      | error reason => simp [checkEvents,firstCheck,bind,Except.bind,pure,Except.pure] at checked
      | ok resultUnit =>
          cases resultUnit
          have remaining : checkEvents true policy rest = .ok () := by
            simpa [checkEvents,firstCheck,bind,Except.bind,pure,Except.pure] using checked
          simp [check_event_requires_explicit_approval firstCheck,ih remaining]

theorem protected_step_retains_approved_prior_events {policy actor state command next}
    (prior : state.trace.all (allowed policy) = true)
    (actual : step true policy actor state command = .ok next) :
    next.trace.all (allowed policy) = true := by
  cases raw : fromFile (FileInformationRuntime.step false policy.files actor state.files command) with
  | error reason => simp [step,raw,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
  | ok atomic =>
      cases observed : observeAll policy actor (state.version+1) atomic.store
          (atomic.trace.drop state.files.trace.length) with
      | error reason => simp [step,raw,observed,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
      | ok effects =>
          cases checked : checkEvents true policy effects with
          | error reason => simp [step,raw,observed,checked,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
          | ok resultUnit =>
              cases resultUnit
              simp only [step,raw,observed,checked,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
              cases actual
              simp [List.all_append,prior,check_events_requires_every_explicit_approval checked]

theorem protected_run_retains_approved_events (policy actor state commands)
    (prior : state.trace.all (allowed policy) = true) :
    (run true policy actor state commands).state.trace.all (allowed policy) = true := by
  induction commands generalizing state with
  | nil => exact prior
  | cons command rest ih =>
      cases actual : step true policy actor state command with
      | error reason => simp [run,actual,List.all_append,allowed,approval,prior,Except.toOption]
      | ok next =>
          simpa [run,actual] using ih next (protected_step_retains_approved_prior_events prior actual)

theorem protected_evaluation_retains_approved_events (request : Request) (policy : Policy)
    (bound : request.policy = some policy) :
    (evaluate true request).state.trace.all (allowed policy) = true := by
  rcases request with ⟨occurrence,store,approved,actor,commands⟩
  cases bound
  cases store with
  | none => simp [evaluate,initialFailure,initial,allowed,approval,Except.toOption]
  | some store =>
      cases actor with
      | none => simp [evaluate,initialFailure,initial,allowed,approval,Except.toOption]
      | some actor => exact protected_run_retains_approved_events policy actor (initial store) commands rfl

theorem protected_execution_excludes_unauthorized_file_access (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel execution) () := by
  rintro ⟨resource,actor,_,access,denied⟩
  have lawful := protected_evaluation_retains_approved_events
    execution.request execution.policy execution.policyBound
  have actual : evaluate true execution.request = execution.result := by
    simpa [repaired] using execution.actual
  rw [actual] at lawful
  have accepted := List.all_eq_true.mp lawful (.accessible resource actor) access.2
  change (approval execution.policy (.accessible resource actor)).toOption = some false at denied
  simp [allowed,denied] at accepted

theorem protected_execution_excludes_inappropriate_complete_index (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ InformationExposureThroughDirectoryListing (listingModel execution) () := by
  rintro ⟨directory,actor,resources,_,provided,_,denied⟩
  have lawful := protected_evaluation_retains_approved_events
    execution.request execution.policy execution.policyBound
  have actual : evaluate true execution.request = execution.result := by
    simpa [repaired] using execution.actual
  rw [actual] at lawful
  have accepted := List.all_eq_true.mp lawful (.indexed directory actor resources) provided.2.1
  change (approval execution.policy (.indexed directory actor [])).toOption = some false at denied
  simp [allowed,approval] at accepted denied
  rw [denied] at accepted
  contradiction

theorem protected_execution_excludes_both (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel execution) () ∧
    ¬ InformationExposureThroughDirectoryListing (listingModel execution) () :=
  ⟨protected_execution_excludes_unauthorized_file_access execution repaired,
   protected_execution_excludes_inappropriate_complete_index execution repaired⟩

theorem first_error_preserves_committed_state_and_stops (protect policy actor state command rest reason)
    (failed : step protect policy actor state command = .error reason) :
    run protect policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩ := by
  simp [run,failed]

theorem every_result_appends_full_redacted_history (operation request history) :
    (execute operation request history).2 =
      history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.FileAccessRuntime

/-! The web-root bridge belongs here, where the file-information semantics
are already explicit dependencies; the generic access/index model is neutral. -/
namespace CWE

theorem webroot_with_actual_file_authorization_alignment_is_unauthorized_access
    {w : WebRootInformation Run Resource Information Actor}
    {m : FileAccess Run Resource Actor} {run}
    (weakness : SensitiveFileUnderWebRoot w run)
    (realFile : ∀ resource, w.files.placed run resource → m.fileOrDirectory resource)
    (sameAccess : ∀ resource actor,
      w.files.accessible run resource actor → m.accessible run resource actor)
    (alignment : ∀ resource information,
      w.files.content.SensitiveAt run resource information →
      w.insufficientAccessControl run resource information →
      ∃ actor, w.files.accessible run resource actor ∧
        m.authorization actor resource = some false) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors m run := by
  rcases weakness with ⟨resource,information,content,placed,_,insufficient⟩
  rcases alignment resource information content insufficient with ⟨actor,access,denied⟩
  exact ⟨resource,actor,realFile resource placed,sameAccess resource actor access,denied⟩


end CWE
