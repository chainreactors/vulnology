import VulnologyExamples.CacheExpirationExamples

namespace VulnologyTests.Proofs.CacheExpirationExamples

theorem case_1473_supported_without_read_full_result : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment cache request = (cache, .completed known known silent)
) :=
CWE.CacheExpirationExamples.supported_without_read_full_result

theorem case_1473_supported_without_read_is_1473 : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
ImproperExpirationOfCachedData (model known silent) ()
) :=
CWE.CacheExpirationExamples.supported_without_read_is_1473

theorem case_1473_actual_read_full_result : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment cache readRequest =
      ({ cache with reads := cache.reads ++ [(key, 42)] }, .completed known known delivered)
) :=
CWE.CacheExpirationExamples.actual_read_full_result

theorem case_1473_denying_reads_does_not_repair_supported_cache : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .denyReads environment cache readRequest = (cache, .completed known known silent) ∧
    ImproperExpirationOfCachedData (model known silent) ()
) :=
CWE.CacheExpirationExamples.denying_reads_does_not_repair_supported_cache

theorem case_1473_report_does_not_change_specification : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .reportOnly environment cache request = (cache, .completed known known ⟨none, true⟩) ∧
    ImproperExpirationOfCachedData (model known ⟨none, true⟩) ()
) :=
CWE.CacheExpirationExamples.report_does_not_change_specification

theorem case_1473_repair_changes_stored_specification : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .repair environment cache request =
      (configuredCache (.specified (.time 120)), .completed known (repair known) ⟨none, true⟩)
) :=
CWE.CacheExpirationExamples.repair_changes_stored_specification

theorem case_1473_repair_preserves_read_and_other_entry : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .repair environment cache readRequest =
      ({ configuredCache (.specified (.time 120)) with reads := cache.reads ++ [(key, 42)] },
        .completed known (repair known) ⟨some 42, true⟩)
) :=
CWE.CacheExpirationExamples.repair_preserves_read_and_other_entry

theorem case_1473_repair_is_not_1473 : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
¬ ImproperExpirationOfCachedData (model (repair known) ⟨some 42, true⟩) ()
) :=
CWE.CacheExpirationExamples.repair_is_not_1473

theorem case_1473_unsupported_unused_cache_is_not_1473 : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment { cache with entries := [(key, disabledEntry)] }
      request =
      (⟨[(key, disabledEntry)], cache.reads⟩, .completed disabledKnown disabledKnown silent) ∧
    ¬ ImproperExpirationOfCachedData (model disabledKnown silent) ()
) :=
CWE.CacheExpirationExamples.unsupported_unused_cache_is_not_1473

theorem case_1473_actual_use_still_matters_when_support_flag_is_false : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment { cache with entries := [(key, disabledEntry)] }
      readRequest =
      (⟨[(key, disabledEntry)], cache.reads ++ [(key, 42)]⟩, .completed disabledKnown disabledKnown delivered) ∧
    ImproperExpirationOfCachedData (model disabledKnown delivered) ()
) :=
CWE.CacheExpirationExamples.actual_use_still_matters_when_support_flag_is_false

theorem case_1473_absolute_time_at_upper_bound_is_sufficient : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment (configuredCache (.specified (.time 120))) request =
      (configuredCache (.specified (.time 120)),
        .completed (configuredKnown (.specified (.time 120)) (some 120))
          (configuredKnown (.specified (.time 120)) (some 120)) ⟨none, true⟩)
) :=
CWE.CacheExpirationExamples.absolute_time_at_upper_bound_is_sufficient

theorem case_1473_absolute_times_admitted : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ deadline : Nat,
    admit environment (configuredCache (.specified (.time deadline))).entries request =
      .ok (configuredKnown (.specified (.time deadline)) (some deadline))
) :=
CWE.CacheExpirationExamples.absolute_times_admitted

theorem case_1473_period_uses_original_cache_origin : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment (configuredCache (.specified (.period 20))) request =
      (configuredCache (.specified (.period 20)),
        .completed (configuredKnown (.specified (.period 20)) (some 120))
          (configuredKnown (.specified (.period 20)) (some 120)) ⟨none, true⟩)
) :=
CWE.CacheExpirationExamples.period_uses_original_cache_origin

theorem case_1473_calendar_date_uses_approved_interpretation : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep environment (configuredCache (.specified (.date 7))) request =
      (configuredCache (.specified (.date 7)),
        .completed (configuredKnown (.specified (.date 7)) (some 120))
          (configuredKnown (.specified (.date 7)) (some 120)) ⟨none, true⟩)
) :=
CWE.CacheExpirationExamples.calendar_date_uses_approved_interpretation

theorem case_1473_expiration_before_required_window_is_insufficient : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
ImproperExpirationOfCachedData (model (configuredKnown (.specified (.time 109)) (some 109)) silent) ()
) :=
CWE.CacheExpirationExamples.expiration_before_required_window_is_insufficient

theorem case_1473_expiration_after_required_window_is_insufficient : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
ImproperExpirationOfCachedData (model (configuredKnown (.specified (.time 121)) (some 121)) silent) ()
) :=
CWE.CacheExpirationExamples.expiration_after_required_window_is_insufficient

theorem case_1473_lower_boundary_is_sufficient : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
(configuredKnown (.specified (.time 110)) (some 110)).Sufficient
) :=
CWE.CacheExpirationExamples.lower_boundary_is_sufficient

theorem case_1473_resetting_origin_really_extends_stored_expiration : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .resetOrigin environment (configuredCache (.specified (.period 20))) readRequest =
      (⟨[(key, resetKnown.entry), (otherKey, otherEntry)], cache.reads ++ [(key, 42)]⟩,
        .completed periodKnown resetKnown delivered) ∧
    ImproperExpirationOfCachedData (model resetKnown delivered) ()
) :=
CWE.CacheExpirationExamples.resetting_origin_really_extends_stored_expiration

theorem case_1473_host_policy_can_explicitly_allow_extended_expiration : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
¬ ImproperExpirationOfCachedData
      (model { resetKnown with policy := ⟨110, 135⟩, validPolicy := by decide } delivered) ()
) :=
CWE.CacheExpirationExamples.host_policy_can_explicitly_allow_extended_expiration

theorem case_1473_absolute_expiration_needs_no_origin_or_current_clock : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
evaluate .keep { environment with now := none }
      ⟨[(key, { configured (.specified (.time 120)) with origin := none })], []⟩ request =
      (⟨[(key, { configured (.specified (.time 120)) with origin := none })], []⟩,
        .completed { configuredKnown (.specified (.time 120)) (some 120) with
            entry := { configured (.specified (.time 120)) with origin := none } }
          { configuredKnown (.specified (.time 120)) (some 120) with
            entry := { configured (.specified (.time 120)) with origin := none } } ⟨none, true⟩)
) :=
CWE.CacheExpirationExamples.absolute_expiration_needs_no_origin_or_current_clock

theorem case_1473_zero_time_and_zero_bound_are_not_missing : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
admit { environment with policies := some [(key, ⟨0, 0⟩)] }
      [(key, configured (.specified (.time 0)))] request =
      .ok ⟨key, configured (.specified (.time 0)), true, .specified (.time 0), some 0, ⟨0, 0⟩, by decide⟩
) :=
CWE.CacheExpirationExamples.zero_time_and_zero_bound_are_not_missing

theorem case_1473_unknown_configuration_is_not_absence : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair environment { cache with entries := [(key, { entry with configuration := none })] }
      request history =
      (({ cache with entries := [(key, { entry with configuration := none })] }, .unavailable .unknownConfiguration request),
        history ++ [⟨55, .unavailable .unknownConfiguration⟩])
) :=
CWE.CacheExpirationExamples.unknown_configuration_is_not_absence

theorem case_1473_unknown_support_is_not_disabled : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .keep environment { cache with entries := [(key, { entry with supported := none })] }
      request history =
      (({ cache with entries := [(key, { entry with supported := none })] }, .unavailable .unknownSupport request),
        history ++ [⟨55, .unavailable .unknownSupport⟩])
) :=
CWE.CacheExpirationExamples.unknown_support_is_not_disabled

theorem case_1473_unknown_policy_is_not_unrestricted : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with policies := none } cache request history =
      ((cache, .unavailable .unknownPolicies request), history ++ [⟨55, .unavailable .unknownPolicies⟩])
) :=
CWE.CacheExpirationExamples.unknown_policy_is_not_unrestricted

theorem case_1473_invalid_policy_retains_error : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with policies := some [(key, ⟨121, 120⟩)] } cache request history =
      ((cache, .unavailable .invalidPolicy request), history ++ [⟨55, .unavailable .invalidPolicy⟩])
) :=
CWE.CacheExpirationExamples.invalid_policy_retains_error

theorem case_1473_duplicate_entries_remain_ambiguous : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair environment { cache with entries := [(key, entry), (key, entry)] } request history =
      (({ cache with entries := [(key, entry), (key, entry)] }, .unavailable .ambiguousEntry request),
        history ++ [⟨55, .unavailable .ambiguousEntry⟩])
) :=
CWE.CacheExpirationExamples.duplicate_entries_remain_ambiguous

theorem case_1473_duplicate_policies_remain_ambiguous : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with policies := some [(key, policy), (key, policy)] } cache request history =
      ((cache, .unavailable .ambiguousPolicy request), history ++ [⟨55, .unavailable .ambiguousPolicy⟩])
) :=
CWE.CacheExpirationExamples.duplicate_policies_remain_ambiguous

theorem case_1473_other_snapshot_is_not_substituted : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair environment { cache with entries := [((9, 7, 2), entry)] } request history =
      (({ cache with entries := [((9, 7, 2), entry)] }, .unavailable .missingEntry request),
        history ++ [⟨55, .unavailable .missingEntry⟩])
) :=
CWE.CacheExpirationExamples.other_snapshot_is_not_substituted

theorem case_1473_other_incarnation_policy_is_not_substituted : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with policies := some [((10, 7, 1), policy)] } cache request history =
      ((cache, .unavailable .missingPolicy request), history ++ [⟨55, .unavailable .missingPolicy⟩])
) :=
CWE.CacheExpirationExamples.other_incarnation_policy_is_not_substituted

theorem case_1473_unknown_calendar_is_not_epoch_time : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with calendar := none } (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .unknownCalendar request),
        history ++ [⟨55, .unavailable .unknownCalendar⟩])
) :=
CWE.CacheExpirationExamples.unknown_calendar_is_not_epoch_time

theorem case_1473_another_entry_calendar_is_not_substituted : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with calendar := some [((otherKey, 7), 120)] }
      (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .missingDate request),
        history ++ [⟨55, .unavailable .missingDate⟩])
) :=
CWE.CacheExpirationExamples.another_entry_calendar_is_not_substituted

theorem case_1473_duplicate_calendar_dates_remain_ambiguous : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair { environment with calendar := some [((key, 7), 120), ((key, 7), 120)] }
      (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .ambiguousDate request),
        history ++ [⟨55, .unavailable .ambiguousDate⟩])
) :=
CWE.CacheExpirationExamples.duplicate_calendar_dates_remain_ambiguous

theorem case_1473_unknown_period_origin_is_not_zero : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .repair environment
      ⟨[(key, { configured (.specified (.period 20)) with origin := none })], cache.reads⟩ request history =
      ((⟨[(key, { configured (.specified (.period 20)) with origin := none })], cache.reads⟩,
          .unavailable .unknownOrigin request), history ++ [⟨55, .unavailable .unknownOrigin⟩])
) :=
CWE.CacheExpirationExamples.unknown_period_origin_is_not_zero

theorem case_1473_resetting_with_unknown_clock_preserves_cache_and_error : (
open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime CWE.CacheExpirationInterpretation CWE.CacheExpirationExamples in
∀ history,
execute .resetOrigin { environment with now := none } (configuredCache (.specified (.period 20))) readRequest history =
      ((configuredCache (.specified (.period 20)), .unavailable .unknownClock readRequest),
        history ++ [⟨55, .unavailable .unknownClock⟩])
) :=
CWE.CacheExpirationExamples.resetting_with_unknown_clock_preserves_cache_and_error

theorem case_1473_repaired_all_inputs_exclude_1473 : (
∀ environment cache request before after observation, (CWE.CacheExpirationRuntime.evaluate .repair environment cache request).2 = .completed before after observation → ¬ CWE.ImproperExpirationOfCachedData (CWE.CacheExpirationInterpretation.model after observation) ()
) :=
CWE.CacheExpirationInterpretation.repaired_execution_excludes_1473

theorem case_1473_all_admitted_reads_remain_available : (
∀ environment cache request known, CWE.CacheExpirationInput.admit environment cache.entries request = .ok known → request.operation = .read → (CWE.CacheExpirationRuntime.evaluate .repair environment cache request).1.reads = cache.reads ++ [(known.key, known.entry.value)]
) :=
CWE.CacheExpirationInterpretation.repaired_read_preserves_availability

theorem case_1473_all_results_retain_history : (
∀ program environment cache request history, (CWE.CacheExpirationRuntime.execute program environment cache request history).2 = history ++ [⟨request.occurrence, CWE.CacheExpirationRuntime.summarize (CWE.CacheExpirationRuntime.evaluate program environment cache request)⟩]
) :=
CWE.CacheExpirationRuntime.audit_preserves_history

theorem case_1473_admission_errors_retain_evidence : (
∀ program environment cache request failure history, CWE.CacheExpirationInput.admit environment cache.entries request = .error failure → CWE.CacheExpirationRuntime.execute program environment cache request history = ((cache, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.CacheExpirationInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.CacheExpirationExamples
