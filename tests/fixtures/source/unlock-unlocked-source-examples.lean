namespace SourceUnlockUnlockedExamples

open CWE CWE.LockProgressRuntime SourceUnlockUnlocked

abbrev request : Request := orderedRequest ⟨7,11⟩ 832
def seed : Machine := execute .ordered request [.second,.second,.second,.second,.second] (initial request)
abbrev history : List Audit :=
  [⟨⟨some 800,some 40,some .second,.blocked⟩,some (.acquire .primary),none⟩,
   ⟨⟨some 801,some 41,none,.error .unsupportedActor⟩,none,none⟩]
def ordinary : Input := ⟨request,[0,0,0,0,0],seed,history⟩
def late : Input := ⟨request,[0,99,1],seed,history⟩
def unknown : Input := ⟨request,[99,0],seed,history⟩
def partialState : Machine := (step .ordered request .first seed).2
def failedPartial : Machine := { partialState with failure := some .unsupportedActor }
def halted : Input := ⟨request,[0,1],failedPartial,history⟩

theorem complete_input_contains_real_prior_effects :
    ordinary.initial.value .primary = 8 ∧ ordinary.initial.value .secondary = 11 ∧
    ordinary.initial.clock = 5 ∧ ordinary.initial.trace.length = 5 ∧
    ordinary.initial.first.cursor = 0 ∧ ordinary.initial.second.cursor = 5 ∧
    ordinary.history = history ∧ ordinary.request.occurrence = 832 := by decide

theorem approved_source_does_real_work :
    (ordered.perform ordinary).evaluation.outcome =
      .executed (execute .ordered request [.first,.first,.first,.first,.first] seed) ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).value .primary = 9 ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).first.cursor = 5 ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).second.cursor = 5 := by decide

theorem first_error_retains_exact_partial_effects_full_raw_schedule_and_history :
    (ordered.perform late).evaluation.outcome = .error .unsupportedActor (some failedPartial) ∧
    (ordered.perform late).source = late ∧ (ordered.perform late).source.schedule = [0,99,1] ∧
    failedPartial.primaryMutex.first.held = some .primary ∧
    failedPartial.second.cursor = 5 ∧ failedPartial.clock = 6 ∧ failedPartial.trace.length = 6 ∧
    (ordered.perform late).evaluation.audit = history ++
      [stepAudit .ordered request .first seed (step .ordered request .first seed),
       ⟨⟨some 832,some 6,none,.error .unsupportedActor⟩,none,none⟩] := by decide

theorem halted_source_has_no_new_call_or_audit :
    (ordered.perform halted).evaluation = ⟨.error .unsupportedActor (some failedPartial),history⟩ ∧
    (ordered.perform halted).source = halted := by decide

theorem all_schedules_safe_from_approved_initial (cells occurrence) :
    ¬ UnlockOfUnlockedResource (SourceUnlockUnlocked.interpretation ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := CWE.UnlockUnlocked.ordered_all_schedules_safe cells occurrence

theorem actual_unlocked_attempt_is_preserved :
    UnlockOfUnlockedResource
      (SourceUnlockUnlocked.interpretation doubleRelease CWE.UnlockUnlockedExamples.request)
      CWE.UnlockUnlockedExamples.singleStart := CWE.UnlockUnlockedExamples.one_attempt_is_sufficient

end SourceUnlockUnlockedExamples
