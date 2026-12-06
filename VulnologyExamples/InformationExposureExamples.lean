import Vulnology.CWE.InformationExposureSamples

namespace CWE.InformationExposureExamples
open InformationExposureRuntime

abbrev Is200 (program : Program) (request : Request) : Prop :=
  ∃ (p : Prepared) (e : Effects) (actual : evaluate program request = .done p e),
    ExposureOfSensitiveInformation (exposureModel program request p e actual) ()
abbrev Is209 (program : Program) (request : Request) : Prop :=
  ∃ (p : Prepared) (e : Effects) (actual : evaluate program request = .done p e),
    SensitiveErrorMessage (insertionModel program request p e actual) ()
abbrev Is532 (program : Program) (request : Request) : Prop :=
  ∃ (p : Prepared) (e : Effects) (actual : evaluate program request = .done p e),
    SensitiveInformationInLog (insertionModel program request p e actual) ()
abbrev Is215 (program : Program) (request : Request) : Prop :=
  ∃ (p : Prepared) (e : Effects) (actual : evaluate program request = .done p e),
    SensitiveInformationInDebuggingCode (insertionModel program request p e actual) ()

theorem self_error_is_209_and_200 : Is209 raw (sample (.error .product)) ∧ Is200 raw (sample (.error .product)) := by
  have actual : evaluate raw (sample (.error .product)) = .done (prepared (.error .product)) (effects (.error .product)) := rfl
  constructor
  · refine ⟨_, _, actual, (effects (.error .product)).artifact, 8421, ?_, .product, [0, 8421], rfl⟩
    exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · refine ⟨_, _, actual, (effects (.error .product)).artifact, 8421, 7, ?_, ?_, rfl⟩
    · exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
    · exact ⟨9, [0, 8421], rfl, rfl, by decide⟩

theorem environment_error_is_209 : Is209 raw (sample (.error .environment)) := by
  have actual : evaluate raw (sample (.error .environment)) = .done (prepared (.error .environment)) (effects (.error .environment)) := rfl
  refine ⟨_, _, actual, (effects (.error .environment)).artifact, 8421, ?_, .environment, [0, 8421], rfl⟩
  exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩

theorem ordinary_message_is_200 : Is200 raw (sample .message) := by
  have actual : evaluate raw (sample .message) = .done (prepared .message) (effects .message) := rfl
  refine ⟨_, _, actual, (effects .message).artifact, 8421, 7, ?_, ?_, rfl⟩
  · exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · exact ⟨9, [0, 8421], rfl, rfl, by decide⟩

theorem log_is_532_and_appends : Is532 raw (sample (.log 3)) ∧
    (effects (.log 3)).logs = [(2, [0]), (3, [0, 8421])] := by
  have actual : evaluate raw (sample (.log 3)) = .done (prepared (.log 3)) (effects (.log 3)) := rfl
  refine ⟨⟨_, _, actual, (effects (.log 3)).artifact, 8421, ?_, 3, [0, 8421], rfl⟩, rfl⟩
  exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩

theorem enabled_debug_is_215_and_200 : Is215 raw (sample (.debug true)) ∧ Is200 raw (sample (.debug true)) := by
  have actual : evaluate raw (sample (.debug true)) = .done (prepared (.debug true)) (effects (.debug true)) := rfl
  constructor
  · refine ⟨_, _, actual, (effects (.debug true)).artifact, 8421, ?_, [.emit [0, 8421]], rfl⟩
    exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · refine ⟨_, _, actual, (effects (.debug true)).artifact, 8421, 7, ?_, ?_, rfl⟩
    · exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
    · exact ⟨9, [0, 8421], rfl, rfl, by decide⟩

theorem disabled_debug_still_215_without_runtime_exposure :
    Is215 raw (sample (.debug false)) ∧ ¬ Is200 raw (sample (.debug false)) ∧
    (effects (.debug false)).debugCode = [.emit [0, 8421]] ∧ (effects (.debug false)).published = none := by
  have actual : evaluate raw (sample (.debug false)) = .done (prepared (.debug false)) (effects (.debug false)) := rfl
  refine ⟨⟨_, _, actual, (effects (.debug false)).artifact, 8421, ?_, [.emit [0, 8421]], rfl⟩, ?_, rfl, rfl⟩
  · exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · rintro ⟨p, e, seen, exposure⟩
    rw [actual] at seen
    cases seen
    exact no_obtained_content_excludes_200 actual (by intros; simp +zetaDelta [effects, prepared, build, publish]) exposure

theorem withheld_error_is_209_without_200 :
    Is209 raw {sample (.error .product) with publication := none} ∧
    ¬ Is200 raw {sample (.error .product) with publication := none} := by
  let req := {sample (.error .product) with publication := none}
  let p := {prepared (.error .product) with access := none}
  let e := {effects (.error .product) with published := none, reading := .notPublished}
  have actual : evaluate raw req = .done p e := rfl
  constructor
  · refine ⟨p, e, actual, e.artifact, 8421, ?_, .product, [0, 8421], rfl⟩
    exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · rintro ⟨otherP, otherE, seen, exposure⟩
    rw [actual] at seen
    cases seen
    exact no_obtained_content_excludes_200 actual (by intros; simp +zetaDelta [effects, prepared, build, publish]) exposure

theorem unreadable_log_is_532_without_200 :
    Is532 raw {sample (.log 3) with access := some [((7, 9), false)]} ∧
    ¬ Is200 raw {sample (.log 3) with access := some [((7, 9), false)]} := by
  let req := {sample (.log 3) with access := some [((7, 9), false)]}
  let p := {prepared (.log 3) with access := some false}
  let e := {effects (.log 3) with reading := .denied}
  have actual : evaluate raw req = .done p e := rfl
  constructor
  · refine ⟨p, e, actual, e.artifact, 8421, ?_, 3, [0, 8421], rfl⟩
    exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · rintro ⟨otherP, otherE, seen, exposure⟩
    rw [actual] at seen
    cases seen
    exact no_obtained_content_excludes_200 actual (by intros; simp +zetaDelta [effects, prepared, build, publish]) exposure

theorem authorized_error_still_209_without_200 :
    Is209 raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), true)]} ∧
    ¬ Is200 raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), true)]} := by
  let req := {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), true)]}
  let p := {prepared (.error .product) with authorizations := [((7, 0), true), ((7, 8421), true)]}
  have actual : evaluate raw req = .done p (effects (.error .product)) := rfl
  constructor
  · refine ⟨p, _, actual, (effects (.error .product)).artifact, 8421, ?_, .product, [0, 8421], rfl⟩
    exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩
  · rintro ⟨otherP, otherE, seen, artifact, information, actor, present, ⟨resource, content, obtained, _, _⟩, denied⟩
    rw [actual] at seen
    cases seen
    have actorSame : actor = 7 := by cases obtained; rfl
    subst actor
    have sensitive : (information, true) ∈ p.classified := present.2.2.2
    have sameInformation : information = 8421 := by simpa [p, prepared] using sensitive
    subst information
    simp [exposureModel, p] at denied

theorem literals_cannot_hide_sensitive_values : Is209 ⟨.literal 8421, false⟩ (sample (.error .product)) := by
  let p := {prepared (.error .product) with classified := [(8421, true)], authorizations := [((7, 8421), false)]}
  let e := {effects (.error .product) with artifact := .error .product [8421], published := some ⟨9, [8421]⟩, reading := .obtained 9 7 [8421]}
  have actual : evaluate ⟨.literal 8421, false⟩ (sample (.error .product)) = .done p e := rfl
  refine ⟨p, e, actual, e.artifact, 8421, ?_, .product, [8421], rfl⟩
  exact ⟨trivial, rfl, by simp +zetaDelta [contentModel, insertionModel, exposureModel, effects, prepared, build, filterContent, Artifact.content, runDebug], by simp +zetaDelta [contentModel, insertionModel, exposureModel, prepared]⟩

theorem approved_lower_precision_has_real_different_content :
    construct [(1, 8421)] (.project 1 100) = .ok [84] ∧
    evaluate ⟨.project 1 100, false⟩ (sample (.error .product)) ≠ .error .unknownSensitivity := by
  constructor
  · rfl
  · intro impossible
    cases impossible

theorem safe_is_available_for_every_sink (sink : Sink) :
    ∃ p e, evaluate safe (sample sink) = .done p e ∧ e.artifact.content = [0] := by
  let p : Prepared := ⟨[(0, false), (8421, true)], some 7, [((7, 0), true)], some true, sink⟩
  have preparedActual : prepare safe (sample sink) = .ok p := by cases sink <;> rfl
  obtain ⟨e, actual⟩ := prepared_execution_is_available preparedActual
  refine ⟨p, e, actual, ?_⟩
  rw [emit_content (evaluate_done actual).2]
  rfl

theorem lower_precision_is_available_and_contains_approved_value (sink : Sink) :
    ∃ p e, evaluate ⟨.project 1 100, false⟩ (sample sink) = .done p e ∧
      e.artifact.content = [84] ∧ ∀ information, (information, true) ∉ p.classified := by
  let p : Prepared := ⟨[(84, false)], some 7, [((7, 84), true)], some true, sink⟩
  have preparedActual : prepare ⟨.project 1 100, false⟩ (sample sink) = .ok p := by cases sink <;> rfl
  obtain ⟨e, actual⟩ := prepared_execution_is_available preparedActual
  refine ⟨p, e, actual, ?_, ?_⟩
  · rw [emit_content (evaluate_done actual).2]
    rfl
  · intro information
    simp [p]

theorem failed_log_write_is_not_an_insertion :
    ¬ Is532 raw {sample (.log 3) with writerAvailable := some false} := by
  rintro ⟨p, e, impossible, _⟩
  cases impossible

theorem redacted_audit_does_not_copy_error_contents :
    summarize (evaluate raw (sample (.error .product))) = .done (.error .product) 2 true true ∧
    summarize (evaluate raw {sample (.error .product) with authorization := none}) = .error .unknownAuthorization := by decide


theorem known_failures_are_explicit :
    evaluate raw {sample (.error .product) with values := none} = .error .unknownValues ∧
    evaluate raw {sample (.error .product) with values := some []} = .error .unknownInformation ∧
    evaluate raw {sample (.error .product) with values := some [(1, 8421), (1, 9)]} = .error .ambiguousInformation ∧
    evaluate raw {sample (.error .product) with sensitivity := none} = .error .unknownSensitivity ∧
    evaluate raw {sample (.error .product) with sensitivity := some [(0, false)]} = .error .unknownSensitivity ∧
    evaluate raw {sample (.error .product) with sensitivity := some [(0, false), (8421, true), (8421, false)]} = .error .ambiguousSensitivity ∧
    evaluate raw {sample (.error .product) with authorization := none} = .error .unknownAuthorization ∧
    evaluate raw {sample (.error .product) with authorization := some [((7, 0), true)]} = .error .unknownAuthorization ∧
    evaluate raw {sample (.error .product) with authorization := some [((7, 0), true), ((7, 8421), false), ((7, 8421), true)]} = .error .ambiguousAuthorization ∧
    evaluate raw {sample (.error .product) with access := none} = .error .unknownAccess ∧
    evaluate raw {sample (.error .product) with access := some []} = .error .unknownAccess ∧
    evaluate raw {sample (.error .product) with access := some [((7, 9), true), ((7, 9), false)]} = .error .ambiguousAccess ∧
    evaluate raw {sample (.error .product) with observer := none} = .error .unknownObservation ∧
    evaluate raw {sample (.error .product) with sink := none} = .error .unknownSink ∧
    evaluate raw {sample (.log 3) with writerAvailable := none} = .error .unknownWriter ∧
    evaluate raw {sample (.log 3) with writerAvailable := some false} = .error .logUnavailable ∧
    evaluate ⟨.project 1 0, false⟩ (sample (.error .product)) = .error .invalidProjection := by decide

end CWE.InformationExposureExamples
