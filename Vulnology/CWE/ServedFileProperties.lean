import Vulnology.CWE.ServedFileModel
import Vulnology.Mod.FileInformationRuntime
import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.ServedFileInterpretation

namespace CWE.ServedFileRuntime

theorem selected_extension_comes_from_actual_bound_filename {policy name selection}
    (actual : select policy name = .ok selection) :
    ∃ filenameValue, filename policy name = .ok filenameValue ∧
      extension filenameValue = .ok selection.extension ∧
      binding policy selection.extension = .ok selection.binding := by
  cases named : filename policy name with
  | error reason => simp [select,named,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
  | ok filenameValue =>
      cases parsed : extension filenameValue with
      | error reason => simp [select,named,parsed,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
      | ok suffix =>
          cases handled : binding policy suffix with
          | error reason => simp [select,named,parsed,handled,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
          | ok bindingValue =>
              cases delivery : deliveryFor policy bindingValue with
              | error reason => simp [select,named,parsed,handled,delivery,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
              | ok deliveryValue =>
                  simp only [select,named,parsed,handled,delivery,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
                  cases actual
                  exact ⟨filenameValue,rfl,parsed,handled⟩

theorem web_selection_is_applicable_only_inside_actual_root {policy store target name under selection}
    (actual : selectWeb policy store target name = .ok (under,selection)) :
    inside policy .web store target = .ok under ∧
      (under = false ∧ selection = none ∨
        ∃ selected, under = true ∧ selection = some selected ∧ select policy name = .ok selected) := by
  cases rooted : inside policy .web store target with
  | error reason => simp [selectWeb,rooted,bind,Except.bind,pure,Except.pure] at actual
  | ok contained =>
      cases contained with
      | false =>
          simp [selectWeb,rooted,bind,Except.bind,pure,Except.pure] at actual
          rcases actual with ⟨rfl,rfl⟩
          exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
      | true =>
          cases selected : select policy name with
          | error reason => simp [selectWeb,rooted,selected,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
          | ok choice =>
              simp [selectWeb,rooted,selected,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
              rcases actual with ⟨rfl,rfl⟩
              exact ⟨rfl,Or.inr ⟨choice,rfl,rfl,rfl⟩⟩

theorem actual_sensitive_ftp_placement_satisfies_220 (execution : Execution)
    (placement : Placement) (information : Nat)
    (recorded : Event.stored placement ∈ execution.result.state.trace)
    (file : isFile placement.resource = true)
    (contains : information ∈ placement.resource.artifact.values)
    (sensitive : FileInformationRuntime.knownSensitive execution.policy.files information = true)
    (ftp : placement.ftp = true) (access : placement.ftpAccess = some .available)
    (denied : FileInformationRuntime.decision (execution.actor,information)
      execution.policy.files.informationAuthorization = some false) :
    SensitiveFileUnderFtpRoot (ftpModel execution) () := by
  refine ⟨placement.resource,information,file,?_,⟨placement,recorded,rfl⟩,
    ⟨placement,recorded,rfl,ftp⟩,?_⟩
  · exact ⟨True.intro,⟨placement,recorded,rfl⟩,contains,sensitive⟩
  · exact ⟨execution.actor,⟨rfl,placement,recorded,rfl,ftp,access⟩,denied⟩

theorem actual_unhandled_web_placement_satisfies_433 (execution : Execution)
    (placement : Placement) (selected : Selection)
    (recorded : Event.stored placement ∈ execution.result.state.trace)
    (file : isFile placement.resource = true)
    (web : placement.web = true) (choice : placement.selection = some selected)
    (parsed : selected.extension = placement.resource.extension)
    (unhandled : selected.binding = .unhandled) :
    UnparsedRawWebContentDelivery (webModel execution) () := by
  exact ⟨placement.resource,file,⟨placement,recorded,rfl⟩,⟨placement,recorded,rfl,web⟩,
    file,placement,selected,recorded,rfl,web,choice,parsed,unhandled⟩

theorem protected_check_requires_every_storage_event_permitted {policy actor events}
    (checked : checkEvents true policy actor events = .ok ()) :
    events.all (permitted policy actor) = true := by
  induction events with
  | nil => rfl
  | cons first rest ih =>
      cases first with
      | stored placement =>
          cases ftp : unsafeFtp policy actor placement <;>
            cases web : unsafeWeb placement <;>
            simp [checkEvents,ftp,web] at checked
          simpa [permitted,ftp,web] using ih checked
      | file event => simpa [permitted] using ih checked
      | served host resource delivery => simpa [permitted] using ih checked
      | failed reason => simpa [permitted] using ih checked

theorem protected_step_preserves_all_prior_permitted_events {policy actor state command next}
    (prior : state.trace.all (permitted policy actor) = true)
    (actual : step true policy actor state command = .ok next) :
    next.trace.all (permitted policy actor) = true := by
  cases performed : perform policy actor state command with
  | error reason => simp [step,performed] at actual
  | ok atomic =>
      cases checked : checkEvents true policy actor atomic.trace with
      | error reason => simp [step,performed,checked] at actual
      | ok resultUnit =>
          cases resultUnit
          simp only [step,performed,checked] at actual
          cases actual
          simp [List.all_append,prior,protected_check_requires_every_storage_event_permitted checked]

theorem protected_run_preserves_permitted_events (policy actor state commands)
    (prior : state.trace.all (permitted policy actor) = true) :
    (run true policy actor state commands).state.trace.all (permitted policy actor) = true := by
  induction commands generalizing state with
  | nil => exact prior
  | cons command rest ih =>
      cases actual : step true policy actor state command with
      | error reason => simp [run,actual,List.all_append,permitted,prior]
      | ok next => simpa [run,actual] using ih next (protected_step_preserves_all_prior_permitted_events prior actual)

theorem protected_evaluation_preserves_permitted_events (request : Request) (policy : Policy) (actor : Nat)
    (policyBound : request.policy = some policy) (actorBound : request.actor = some actor) :
    (evaluate true request).state.trace.all (permitted policy actor) = true := by
  rcases request with ⟨occurrence,store,approved,boundActor,commands⟩
  cases policyBound
  cases actorBound
  cases store with
  | none => simp [evaluate,initialFailure,initial,permitted]
  | some store => exact protected_run_preserves_permitted_events policy actor (initial store) commands rfl

theorem protected_execution_preserves_permitted_events (execution : Execution)
    (repaired : execution.protect = true) :
    execution.result.state.trace.all (permitted execution.policy execution.actor) = true := by
  have permitted := protected_evaluation_preserves_permitted_events
    execution.request execution.policy execution.actor execution.policyBound execution.actorBound
  have actual : evaluate true execution.request = execution.result := by
    simpa [repaired] using execution.actual
  simpa [actual] using permitted

theorem protected_execution_excludes_sensitive_ftp_storage (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ SensitiveFileUnderFtpRoot (ftpModel execution) () := by
  rintro ⟨resource,information,_,content,_,_,insufficient⟩
  rcases content with ⟨_,_,contains,sensitive⟩
  rcases insufficient with ⟨actor,access,denied⟩
  rcases access with ⟨sameActor,placement,member,sameResource,ftp,availability⟩
  subst actor
  subst resource
  change information ∈ placement.resource.artifact.values at contains
  change FileInformationRuntime.knownSensitive execution.policy.files information = true at sensitive
  have deniedValue : placement.resource.artifact.values.any (sensitiveDenied execution.policy execution.actor) = true :=
    List.any_eq_true.mpr ⟨information,contains,by simp [sensitiveDenied,sensitive,denied]⟩
  have bad : unsafeFtp execution.policy execution.actor placement = true := by
    simp [unsafeFtp,ftp,availability,deniedValue]
  have approved := List.all_eq_true.mp (protected_execution_preserves_permitted_events execution repaired)
    (.stored placement) member
  simp [permitted,bad] at approved

theorem protected_execution_excludes_unhandled_web_storage (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ UnparsedRawWebContentDelivery (webModel execution) () := by
  rintro ⟨resource,_,_,_,_,unhandled⟩
  rcases unhandled with ⟨placement,selected,member,sameResource,web,chosen,_,unhandled⟩
  subst resource
  have bad : unsafeWeb placement = true := by simp [unsafeWeb,web,chosen,unhandled]
  have approved := List.all_eq_true.mp (protected_execution_preserves_permitted_events execution repaired)
    (.stored placement) member
  simp [permitted,bad] at approved

theorem protected_execution_excludes_both (execution : Execution)
    (repaired : execution.protect = true) :
    ¬ SensitiveFileUnderFtpRoot (ftpModel execution) () ∧
    ¬ UnparsedRawWebContentDelivery (webModel execution) () :=
  ⟨protected_execution_excludes_sensitive_ftp_storage execution repaired,
   protected_execution_excludes_unhandled_web_storage execution repaired⟩

theorem first_error_retains_all_committed_effects_and_stops (protect policy actor state command rest reason)
    (failed : step protect policy actor state command = .error reason) :
    run protect policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩ := by simp [run,failed]

theorem every_result_appends_full_redacted_prior_history (operation request history) :
    (execute operation request history).2 =
      history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.ServedFileRuntime

/-! Bridges explicitly add access, sensitive-content and permission alignment;
the taxonomy does not supply them. These dependencies stay out of the core. -/
namespace CWE

theorem ftp_storage_with_actual_file_authorization_alignment_is_552
    {f : FtpRootInformation Run Artifact Information Root} {m : FileAccess Run Artifact Actor} {run}
    (weakness : SensitiveFileUnderFtpRoot f run)
    (fileAlignment : ∀ artifact, f.storage.file artifact → m.fileOrDirectory artifact)
    (accessAlignment : ∀ artifact information,
      f.content.SensitiveAt run artifact information → f.storage.underRoot run f.ftpRoot artifact →
      f.insufficientAccessControl run artifact information →
      ∃ actor, m.accessible run artifact actor ∧ m.authorization actor artifact = some false) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors m run := by
  rcases weakness with ⟨artifact,information,file,content,_,under,insufficient⟩
  rcases accessAlignment artifact information content under insufficient with ⟨actor,access,denied⟩
  exact ⟨artifact,actor,fileAlignment artifact file,access,denied⟩

theorem unhandled_web_storage_with_sensitive_access_alignment_is_219
    {u : UnparsedWebStorage Run Artifact Root Extension}
    {w : WebRootInformation Run Artifact Information Actor} {run}
    (weakness : UnparsedRawWebContentDelivery u run)
    (samePlacement : ∀ artifact, u.storage.stored run artifact → w.files.placed run artifact)
    (sameRoot : ∀ artifact, u.storage.underRoot run u.webRoot artifact → w.underDocumentRoot run artifact)
    (accessAlignment : ∀ artifact, u.rawOrSupportingCode artifact →
      u.knownUnhandled run artifact (u.extension artifact) →
      ∃ information actor, w.files.content.SensitiveAt run artifact information ∧
        w.files.accessible run artifact actor ∧ w.files.informationAuthorization actor information = some false ∧
        w.insufficientAccessControl run artifact information) :
    SensitiveFileUnderWebRoot w run := by
  rcases weakness with ⟨artifact,_,stored,under,raw,unhandled⟩
  rcases accessAlignment artifact raw unhandled with ⟨information,_,content,_,_,insufficient⟩
  exact ⟨artifact,information,content,samePlacement artifact stored,sameRoot artifact under,insufficient⟩

end CWE
