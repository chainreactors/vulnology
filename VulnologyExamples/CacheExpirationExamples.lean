import Vulnology.CWE.CacheExpirationInterpretation

namespace CWE.CacheExpirationExamples

open CacheExpirationInput CacheExpirationRuntime CacheExpirationInterpretation

abbrev key : Key := (10, 7, 2)
abbrev otherKey : Key := (10, 8, 1)
abbrev request : Request := ⟨55, 10, (7, 2), .inspect⟩
abbrev readRequest : Request := { request with operation := .read }
abbrev entry : Entry := ⟨some true, some .absent, some 100, 42⟩
abbrev otherEntry : Entry := ⟨some false, some (.specified (.time 200)), some 180, 99⟩
abbrev cache : Cache := ⟨[(key, entry), (otherKey, otherEntry)], [(otherKey, 99)]⟩
abbrev policy : ExpirationPolicy := ⟨110, 120⟩
abbrev environment : Environment := ⟨some [(key, policy)], some [((key, 7), 120)], some 115⟩
abbrev known : Known := ⟨key, entry, true, .absent, none, policy, by decide⟩
abbrev silent : Observation := ⟨none, false⟩
abbrev delivered : Observation := ⟨some 42, false⟩
abbrev disabledEntry : Entry := { entry with supported := some false }
abbrev disabledKnown : Known := { known with entry := disabledEntry, supported := false }

def configured (configuration : Configuration) : Entry :=
  { entry with configuration := some configuration }

def configuredCache (configuration : Configuration) : Cache :=
  { cache with entries := [(key, configured configuration), (otherKey, otherEntry)] }

def configuredKnown (configuration : Configuration) (deadline : Option Nat) : Known :=
  { known with entry := configured configuration, configuration := configuration, deadline := deadline }

theorem supported_without_read_full_result :
    evaluate .keep environment cache request = (cache, .completed known known silent) := rfl

theorem supported_without_read_is_1473 : ImproperExpirationOfCachedData (model known silent) () := by
  rw [defect_iff]
  exact ⟨Or.inl rfl, fun impossible => impossible⟩

theorem actual_read_full_result :
    evaluate .keep environment cache readRequest =
      ({ cache with reads := cache.reads ++ [(key, 42)] }, .completed known known delivered) := rfl

theorem denying_reads_does_not_repair_supported_cache :
    evaluate .denyReads environment cache readRequest = (cache, .completed known known silent) ∧
    ImproperExpirationOfCachedData (model known silent) () :=
  ⟨rfl, supported_without_read_is_1473⟩

theorem report_does_not_change_specification :
    evaluate .reportOnly environment cache request = (cache, .completed known known ⟨none, true⟩) ∧
    ImproperExpirationOfCachedData (model known ⟨none, true⟩) () := by
  exact ⟨rfl, (defect_iff _ _).mpr ⟨Or.inl rfl, fun impossible => impossible⟩⟩

theorem repair_changes_stored_specification :
    evaluate .repair environment cache request =
      (configuredCache (.specified (.time 120)), .completed known (repair known) ⟨none, true⟩) := rfl

theorem repair_preserves_read_and_other_entry :
    evaluate .repair environment cache readRequest =
      ({ configuredCache (.specified (.time 120)) with reads := cache.reads ++ [(key, 42)] },
        .completed known (repair known) ⟨some 42, true⟩) := rfl

theorem repair_is_not_1473 : ¬ ImproperExpirationOfCachedData (model (repair known) ⟨some 42, true⟩) () :=
  adequate_specification_excludes_1473 _ _ (repair_is_sufficient known)

theorem unsupported_unused_cache_is_not_1473 :
    evaluate .keep environment { cache with entries := [(key, disabledEntry)] }
      request =
      (⟨[(key, disabledEntry)], cache.reads⟩, .completed disabledKnown disabledKnown silent) ∧
    ¬ ImproperExpirationOfCachedData (model disabledKnown silent) () := by
  refine ⟨rfl, ?_⟩
  rw [defect_iff]
  simp [silent]

theorem actual_use_still_matters_when_support_flag_is_false :
    evaluate .keep environment { cache with entries := [(key, disabledEntry)] }
      readRequest =
      (⟨[(key, disabledEntry)], cache.reads ++ [(key, 42)]⟩, .completed disabledKnown disabledKnown delivered) ∧
    ImproperExpirationOfCachedData (model disabledKnown delivered) () := by
  refine ⟨rfl, ?_⟩
  rw [defect_iff]
  exact ⟨Or.inr rfl, fun impossible => impossible⟩

theorem absolute_time_at_upper_bound_is_sufficient :
    evaluate .keep environment (configuredCache (.specified (.time 120))) request =
      (configuredCache (.specified (.time 120)),
        .completed (configuredKnown (.specified (.time 120)) (some 120))
          (configuredKnown (.specified (.time 120)) (some 120)) ⟨none, true⟩) := rfl

theorem absolute_times_admitted : ∀ deadline : Nat,
    admit environment (configuredCache (.specified (.time deadline))).entries request =
      .ok (configuredKnown (.specified (.time deadline)) (some deadline)) := by
  intro deadline
  rfl

theorem period_uses_original_cache_origin :
    evaluate .keep environment (configuredCache (.specified (.period 20))) request =
      (configuredCache (.specified (.period 20)),
        .completed (configuredKnown (.specified (.period 20)) (some 120))
          (configuredKnown (.specified (.period 20)) (some 120)) ⟨none, true⟩) := rfl

theorem calendar_date_uses_approved_interpretation :
    evaluate .keep environment (configuredCache (.specified (.date 7))) request =
      (configuredCache (.specified (.date 7)),
        .completed (configuredKnown (.specified (.date 7)) (some 120))
          (configuredKnown (.specified (.date 7)) (some 120)) ⟨none, true⟩) := rfl

theorem expiration_before_required_window_is_insufficient :
    ImproperExpirationOfCachedData (model (configuredKnown (.specified (.time 109)) (some 109)) silent) () := by
  rw [defect_iff]
  exact ⟨Or.inl rfl, by decide⟩

theorem expiration_after_required_window_is_insufficient :
    ImproperExpirationOfCachedData (model (configuredKnown (.specified (.time 121)) (some 121)) silent) () := by
  rw [defect_iff]
  exact ⟨Or.inl rfl, by decide⟩

theorem lower_boundary_is_sufficient :
    (configuredKnown (.specified (.time 110)) (some 110)).Sufficient := by decide

abbrev periodKnown : Known := configuredKnown (.specified (.period 20)) (some 120)
abbrev resetKnown : Known :=
  { periodKnown with entry := { periodKnown.entry with origin := some 115 }, deadline := some 135 }

theorem resetting_origin_really_extends_stored_expiration :
    evaluate .resetOrigin environment (configuredCache (.specified (.period 20))) readRequest =
      (⟨[(key, resetKnown.entry), (otherKey, otherEntry)], cache.reads ++ [(key, 42)]⟩,
        .completed periodKnown resetKnown delivered) ∧
    ImproperExpirationOfCachedData (model resetKnown delivered) () := by
  refine ⟨rfl, ?_⟩
  rw [defect_iff]
  exact ⟨Or.inl rfl, by decide⟩

theorem host_policy_can_explicitly_allow_extended_expiration :
    ¬ ImproperExpirationOfCachedData
      (model { resetKnown with policy := ⟨110, 135⟩, validPolicy := by decide } delivered) () :=
  adequate_specification_excludes_1473 _ _ (by decide)

theorem absolute_expiration_needs_no_origin_or_current_clock :
    evaluate .keep { environment with now := none }
      ⟨[(key, { configured (.specified (.time 120)) with origin := none })], []⟩ request =
      (⟨[(key, { configured (.specified (.time 120)) with origin := none })], []⟩,
        .completed { configuredKnown (.specified (.time 120)) (some 120) with
            entry := { configured (.specified (.time 120)) with origin := none } }
          { configuredKnown (.specified (.time 120)) (some 120) with
            entry := { configured (.specified (.time 120)) with origin := none } } ⟨none, true⟩) := rfl

theorem zero_time_and_zero_bound_are_not_missing :
    admit { environment with policies := some [(key, ⟨0, 0⟩)] }
      [(key, configured (.specified (.time 0)))] request =
      .ok ⟨key, configured (.specified (.time 0)), true, .specified (.time 0), some 0, ⟨0, 0⟩, by decide⟩ := rfl

theorem unknown_configuration_is_not_absence (history) :
    execute .repair environment { cache with entries := [(key, { entry with configuration := none })] }
      request history =
      (({ cache with entries := [(key, { entry with configuration := none })] }, .unavailable .unknownConfiguration request),
        history ++ [⟨55, .unavailable .unknownConfiguration⟩]) := rfl

theorem unknown_support_is_not_disabled (history) :
    execute .keep environment { cache with entries := [(key, { entry with supported := none })] }
      request history =
      (({ cache with entries := [(key, { entry with supported := none })] }, .unavailable .unknownSupport request),
        history ++ [⟨55, .unavailable .unknownSupport⟩]) := rfl

theorem unknown_policy_is_not_unrestricted (history) :
    execute .repair { environment with policies := none } cache request history =
      ((cache, .unavailable .unknownPolicies request), history ++ [⟨55, .unavailable .unknownPolicies⟩]) := rfl

theorem invalid_policy_retains_error (history) :
    execute .repair { environment with policies := some [(key, ⟨121, 120⟩)] } cache request history =
      ((cache, .unavailable .invalidPolicy request), history ++ [⟨55, .unavailable .invalidPolicy⟩]) := rfl

theorem duplicate_entries_remain_ambiguous (history) :
    execute .repair environment { cache with entries := [(key, entry), (key, entry)] } request history =
      (({ cache with entries := [(key, entry), (key, entry)] }, .unavailable .ambiguousEntry request),
        history ++ [⟨55, .unavailable .ambiguousEntry⟩]) := rfl

theorem duplicate_policies_remain_ambiguous (history) :
    execute .repair { environment with policies := some [(key, policy), (key, policy)] } cache request history =
      ((cache, .unavailable .ambiguousPolicy request), history ++ [⟨55, .unavailable .ambiguousPolicy⟩]) := rfl

theorem other_snapshot_is_not_substituted (history) :
    execute .repair environment { cache with entries := [((9, 7, 2), entry)] } request history =
      (({ cache with entries := [((9, 7, 2), entry)] }, .unavailable .missingEntry request),
        history ++ [⟨55, .unavailable .missingEntry⟩]) := rfl

theorem other_incarnation_policy_is_not_substituted (history) :
    execute .repair { environment with policies := some [((10, 7, 1), policy)] } cache request history =
      ((cache, .unavailable .missingPolicy request), history ++ [⟨55, .unavailable .missingPolicy⟩]) := rfl

theorem unknown_calendar_is_not_epoch_time (history) :
    execute .repair { environment with calendar := none } (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .unknownCalendar request),
        history ++ [⟨55, .unavailable .unknownCalendar⟩]) := rfl

theorem another_entry_calendar_is_not_substituted (history) :
    execute .repair { environment with calendar := some [((otherKey, 7), 120)] }
      (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .missingDate request),
        history ++ [⟨55, .unavailable .missingDate⟩]) := rfl

theorem duplicate_calendar_dates_remain_ambiguous (history) :
    execute .repair { environment with calendar := some [((key, 7), 120), ((key, 7), 120)] }
      (configuredCache (.specified (.date 7))) request history =
      ((configuredCache (.specified (.date 7)), .unavailable .ambiguousDate request),
        history ++ [⟨55, .unavailable .ambiguousDate⟩]) := rfl

theorem unknown_period_origin_is_not_zero (history) :
    execute .repair environment
      ⟨[(key, { configured (.specified (.period 20)) with origin := none })], cache.reads⟩ request history =
      ((⟨[(key, { configured (.specified (.period 20)) with origin := none })], cache.reads⟩,
          .unavailable .unknownOrigin request), history ++ [⟨55, .unavailable .unknownOrigin⟩]) := rfl

theorem resetting_with_unknown_clock_preserves_cache_and_error (history) :
    execute .resetOrigin { environment with now := none } (configuredCache (.specified (.period 20))) readRequest history =
      ((configuredCache (.specified (.period 20)), .unavailable .unknownClock readRequest),
        history ++ [⟨55, .unavailable .unknownClock⟩]) := rfl

end CWE.CacheExpirationExamples
