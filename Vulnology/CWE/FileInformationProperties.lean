import Vulnology.CWE.FileInformation
import Vulnology.CWE.FileInformationRuntime
import Vulnology.CWE.FileInformationInterpretation

namespace CWE.FileInformationRuntime

theorem validated_values_have_explicit_approvals {policy actor values}
    (validated : validateValues policy actor values = .ok ()) :
    ∀ value ∈ values, ∃ sensitive authorized,
      unique .unknownInformation .ambiguousInformation value policy.sensitivity = .ok sensitive ∧
      unique .unknownAuthorization .ambiguousAuthorization (actor,value) policy.informationAuthorization = .ok authorized := by
  induction values with
  | nil => simp
  | cons first rest ih =>
      cases sensitivity : unique .unknownInformation .ambiguousInformation first policy.sensitivity with
      | error reason => simp [validateValues,sensitivity] at validated
      | ok sensitive =>
          cases authorization : unique .unknownAuthorization .ambiguousAuthorization (actor,first) policy.informationAuthorization with
          | error reason => simp [validateValues,sensitivity,authorization] at validated
          | ok authorized =>
              simp only [validateValues,sensitivity,authorization] at validated
              intro value member
              rcases List.mem_cons.mp member with same | member
              · subst value; exact ⟨sensitive,authorized,sensitivity,authorization⟩
              · exact ih validated value member

theorem known_public_is_not_sensitive {policy : Policy} {value : Nat}
    (public : knownPublic policy value = true) : knownSensitive policy value = false := by
  unfold knownPublic knownSensitive at *
  cases h : unique .unknownInformation .ambiguousInformation value policy.sensitivity with
  | error reason => simp [h] at public
  | ok value => cases value <;> simp_all

theorem approved_information_is_never_projected_as_denied [BEq Key]
    {entries : List (Key × Bool)} {key : Key}
    (approved : ∀ entry ∈ entries, entry.2 = true) : decision key entries ≠ some false := by
  intro denied
  cases query : unique .unknownAuthorization .ambiguousAuthorization key entries with
  | error reason => simp [decision,query] at denied
  | ok value =>
      have allowed : value = true := CheckedInput.lookupUnique_preserves_values approved query
      simp [decision,query,allowed] at denied

theorem step_appends_actual_events {scrub policy actor state command next}
    (actual : step scrub policy actor state command = .ok next) :
    ∃ events, next.trace = state.trace ++ events := by
  cases h : perform scrub policy actor state command with
  | error reason => simp [step, h] at actual
  | ok atomic =>
      cases validated : validateEvents policy actor atomic.trace with
      | error reason => simp [step,h,validated] at actual
      | ok checked =>
          simp only [step,h,validated] at actual
          split at actual
          · contradiction
          · cases actual; exact ⟨atomic.trace, rfl⟩

theorem repaired_step_preserves_public {policy actor state command next}
    (prior : state.trace.all (eventPublic policy) = true)
    (actual : step true policy actor state command = .ok next) :
    next.trace.all (eventPublic policy) = true := by
  cases h : perform true policy actor state command with
  | error reason => simp [step, h] at actual
  | ok atomic =>
      cases validated : validateEvents policy actor atomic.trace with
      | error reason => simp [step,h,validated] at actual
      | ok checked =>
          cases clean : atomic.trace.all (eventPublic policy) <;>
            simp [step,h,validated,clean] at actual
          cases actual
          simp [List.all_append,prior,clean]

theorem each_step_commits_only_validated_artifacts {scrub policy actor state command next}
    (actual : step scrub policy actor state command = .ok next) :
    ∃ events, next.trace = state.trace ++ events ∧ validateEvents policy actor events = .ok () := by
  cases h : perform scrub policy actor state command with
  | error reason => simp [step,h] at actual
  | ok atomic =>
      cases validated : validateEvents policy actor atomic.trace with
      | error reason => simp [step,h,validated] at actual
      | ok checked =>
          cases checked
          simp only [step,h,validated] at actual
          split at actual
          · contradiction
          · cases actual; exact ⟨atomic.trace,rfl,validated⟩

def onlyArtifact (event : Event) (artifact : Artifact) : Bool :=
  match event with
  | .placed actual _ _ _ | .read _ actual | .listed _ actual => decide (actual = artifact)
  | _ => true
theorem produced_artifact_is_actual_artifact {execution : Execution} {artifact target}
    (only : execution.result.state.trace.all (fun event => onlyArtifact event target) = true)
    (produced : (contentModel execution).produced () artifact) : artifact = target := by
  rcases List.any_eq_true.mp produced with ⟨event,member,carried⟩
  have unique := List.all_eq_true.mp only event member
  cases event <;> simp [carries,onlyArtifact] at carried unique
  all_goals exact carried.symm.trans unique
theorem accessible_actor_is_bound_actor {execution artifact actor}
    (access : accessible execution artifact actor = true) : actor = execution.actor := by
  have same : (actor == execution.actor) = true := by
    cases equal : (actor == execution.actor)
    · simp [accessible,equal] at access
    · rfl
  exact beq_iff_eq.mp same

theorem repaired_run_preserves_public (policy actor state commands)
    (prior : state.trace.all (eventPublic policy) = true) :
    (run true policy actor state commands).state.trace.all (eventPublic policy) = true := by
  induction commands generalizing state with
  | nil => exact prior
  | cons command rest ih =>
      cases actual : step true policy actor state command with
      | error reason => simp [run, actual, List.all_append, eventPublic, prior]
      | ok next =>
          simpa [run, actual] using ih next (repaired_step_preserves_public prior actual)

theorem repaired_evaluation_preserves_public (request : Request) (policy : Policy)
    (bound : request.policy = some policy) :
    (evaluate true request).state.trace.all (eventPublic policy) = true := by
  rcases request with ⟨occurrence, store, approved, actor, commands⟩
  cases bound
  cases store with
  | none => simp [evaluate, initialFailure, initial, eventPublic]
  | some store =>
      cases actor with
      | none => simp [evaluate, initialFailure, initial, eventPublic]
      | some actor =>
          exact repaired_run_preserves_public policy actor (initial store) commands rfl

theorem repaired_execution_has_no_sensitive_content (execution : Execution)
    (repaired : execution.scrub = true) :
    ∀ artifact information, ¬ (contentModel execution).SensitiveAt () artifact information := by
  intro artifact information content
  rcases content with ⟨_, produced, contains, sensitive⟩
  have clean := repaired_evaluation_preserves_public execution.request execution.policy execution.policyBound
  have actual : evaluate true execution.request = execution.result := by
    simpa [repaired] using execution.actual
  rw [actual] at clean
  rcases List.any_eq_true.mp produced with ⟨event, member, carriesArtifact⟩
  have eventClean := List.all_eq_true.mp clean event member
  cases event <;> simp [carries, eventPublic] at carriesArtifact eventClean
  all_goals
    subst artifact
    have public := eventClean information contains
    have notSensitive := known_public_is_not_sensitive public
    change knownSensitive execution.policy information = true at sensitive
    simp [notSensitive] at sensitive

theorem repaired_execution_excludes_all (execution : Execution)
    (repaired : execution.scrub = true) :
    ¬ SensitiveInformationInAccessibleFile (fileModel execution) () ∧
    ¬ SensitiveInformationInSource (sourceModel execution) () ∧
    ¬ SensitiveInformationInInclude (sourceModel execution) () ∧
    ¬ SensitiveFileUnderWebRoot (webModel execution) () :=
  no_sensitive_file_content_excludes_all
    (m := sourceModel execution) (w := webModel execution) rfl
    (repaired_execution_has_no_sensitive_content execution repaired)

theorem first_error_stops_and_keeps_prior_state (scrub policy actor state command rest reason)
    (failed : step scrub policy actor state command = .error reason) :
    run scrub policy actor state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.failed reason]}, .error reason⟩ := by
  simp [run, failed]

theorem every_result_retains_full_redacted_history (operation request history) :
    (execute operation request history).2 =
      history ++ [⟨request.occurrence, summarize (operation request)⟩] := rfl

end CWE.FileInformationRuntime
