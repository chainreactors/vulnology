import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.InformationExposureRuntime

namespace CWE.InformationExposureRuntime

theorem scrub_removes_sensitive_values (classified : List (Nat × Bool)) (information : Nat)
    (present : information ∈ filterContent true classified) :
    (information, true) ∉ classified := by
  simpa [filterContent] using (List.mem_filter.mp present).2

theorem build_content (scrub prepared request) :
    (build scrub prepared request).artifact.content = filterContent scrub prepared.classified := by
  cases sink : prepared.sink <;> simp [build, sink, Artifact.content, runDebug]

theorem emit_content {scrub prepared request effects}
    (actual : emit scrub prepared request = .ok effects) :
    effects.artifact.content = filterContent scrub prepared.classified := by
  simp only [emit, bind, Except.bind] at actual
  split at actual
  · contradiction
  · cases actual
    exact build_content scrub prepared request

theorem prepare_access_is_known {program request prepared}
    (actual : prepare program request = .ok prepared) :
    prepared.actor = none ∨ request.publication = none ∨ ∃ allowed, prepared.access = some allowed := by
  unfold prepare at actual
  simp only [bind, Except.bind, pure, Except.pure] at actual
  repeat' first | split at actual | (simp_all; done)
  all_goals cases actual <;> cases publication : request.publication <;> simp_all


theorem read_total_of_known_access (resource : Option Resource) (actor : Option Nat) (access : Option Bool)
    (known : actor = none ∨ resource = none ∨ ∃ allowed, access = some allowed) :
    ∃ reading, read resource actor access = .ok reading := by
  rcases known with noActor | noResource | ⟨allowed, knownAccess⟩
  · subst actor
    exact ⟨.notRequested, rfl⟩
  · subst resource
    cases actor <;> exact ⟨_, rfl⟩
  · subst access
    cases actor <;> cases resource <;> cases allowed <;> exact ⟨_, rfl⟩

theorem emit_total_after_prepare {program request prepared}
    (actual : prepare program request = .ok prepared) :
    ∃ effects, emit program.scrub prepared request = .ok effects := by
  let built := build program.scrub prepared request
  let published := publish request.publication built.deliverable
  have known : prepared.actor = none ∨ published = none ∨ ∃ allowed, prepared.access = some allowed := by
    rcases prepare_access_is_known actual with noActor | noPublication | access
    · exact Or.inl noActor
    · exact Or.inr (Or.inl (by simp [published, publish, noPublication]))
    · exact Or.inr (Or.inr access)
  obtain ⟨reading, readActual⟩ := read_total_of_known_access published prepared.actor prepared.access known
  refine ⟨⟨built.artifact, built.logs, built.debugCode, published, reading⟩, ?_⟩
  dsimp only [emit]
  rw [readActual]
  rfl


theorem evaluate_done {program request prepared effects}
    (actual : evaluate program request = .done prepared effects) :
    prepare program request = .ok prepared ∧ emit program.scrub prepared request = .ok effects := by
  unfold evaluate at actual
  split at actual
  · contradiction
  · rename_i input preparedActual
    split at actual
    · contradiction
    · cases actual
      exact ⟨preparedActual, by assumption⟩

theorem prepared_execution_is_available {program request prepared}
    (actual : prepare program request = .ok prepared) :
    ∃ effects, evaluate program request = .done prepared effects := by
  obtain ⟨effects, emitted⟩ := emit_total_after_prepare actual
  exact ⟨effects, by simp [evaluate, actual, emitted]⟩


theorem scrubbing_excludes_sensitive_content {program request prepared effects}
    (scrub : program.scrub = true)
    (actual : evaluate program request = .done prepared effects) :
    ∀ artifact information,
      ¬ (contentModel program request prepared effects actual).SensitiveAt () artifact information := by
  intro artifact information content
  rcases content with ⟨_, produced, contained, sensitive⟩
  have same : artifact = effects.artifact := produced
  subst artifact
  have emitted := emit_content (evaluate_done actual).2
  rw [scrub] at emitted
  have present : information ∈ filterContent true prepared.classified := by
    simpa only [← emitted] using contained
  exact scrub_removes_sensitive_values prepared.classified information present sensitive

theorem scrubbing_excludes_all_four {program request prepared effects}
    (scrub : program.scrub = true)
    (actual : evaluate program request = .done prepared effects) :
    ¬ ExposureOfSensitiveInformation (exposureModel program request prepared effects actual) () ∧
    ¬ SensitiveErrorMessage (insertionModel program request prepared effects actual) () ∧
    ¬ SensitiveInformationInLog (insertionModel program request prepared effects actual) () ∧
    ¬ SensitiveInformationInDebuggingCode (insertionModel program request prepared effects actual) () := by
  have safe := scrubbing_excludes_sensitive_content scrub actual
  exact ⟨noSensitiveContent_excludes_exposure safe,
    noSensitiveContent_excludes_insertions safe⟩

theorem every_result_is_audited (operation request history) :
    execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩]) := rfl

end CWE.InformationExposureRuntime

namespace CWE.InformationExposureRuntime

theorem no_obtained_content_excludes_200 {program request prepared effects}
    (actual : evaluate program request = .done prepared effects)
    (unreadable : ∀ resource actor content, effects.reading ≠ .obtained resource actor content) :
    ¬ ExposureOfSensitiveInformation (exposureModel program request prepared effects actual) () := by
  rintro ⟨artifact, information, actor, _, ⟨resource, content, readActual, _, _⟩, _⟩
  exact unreadable resource actor content readActual

theorem unknown_authorization_cannot_establish_200
    {m : InformationExposure Occurrence Artifact Information Actor} {occurrence}
    (unknown : ∀ actor information, m.authorization actor information = none) :
    ¬ ExposureOfSensitiveInformation m occurrence := by
  rintro ⟨_, information, actor, _, _, unauthorized⟩
  rw [unknown] at unauthorized
  contradiction

end CWE.InformationExposureRuntime
