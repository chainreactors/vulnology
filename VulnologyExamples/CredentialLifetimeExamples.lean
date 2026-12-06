import Vulnology.CWE.CredentialLifetimeInterpretation

namespace CWE.CredentialLifetimeExamples

open CredentialLifetimeInput CredentialLifetimeRuntime CredentialLifetimeInterpretation

abbrev key : Key := (10, 7, 2)
abbrev request : Request := ⟨55, 10, (7, 2), .generate⟩
abbrev reliance : Request := { request with operation := .rely }
abbrev receipt : Request := { request with operation := .receive }
abbrev state : CredentialLifetimeRuntime.State := ⟨[((9, 1, 1), .finite 1 2)], [((9, 2, 1), .finite 3 4)]⟩
abbrev environment : Environment :=
  ⟨some [(key, some (.finite 100 200))], some [(key, 10)], some 195⟩
abbrev bad : Known := ⟨key, .bounded 100 200 10⟩
abbrev generated : Observation := ⟨true, [.generated key bad.context.lifetime], false⟩
abbrev relied : Observation := ⟨true, [.relied key bad.context.lifetime], false⟩
abbrev received : Observation := ⟨true, [.received key bad.context.lifetime], false⟩
abbrev denied : Observation := ⟨false, [], false⟩
abbrev legalEnvironment : Environment :=
  { environment with lifetimes := some [(key, some (.finite 190 200))] }
abbrev legal : Known := ⟨key, .bounded 190 200 10⟩

theorem unchecked_generation_full_result :
    evaluate .unchecked environment state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] }, .completed bad generated) := rfl

theorem unchecked_reliance_full_result :
    evaluate .unchecked environment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 100 200)] }, .completed bad relied) := rfl

theorem generation_is_1472 : GenerationOfCredentialWithLongExpiration (model bad generated) () := by
  rw [defect_iff]
  exact ⟨Or.inl (List.mem_singleton_self _), by decide⟩

theorem reliance_is_1472 : GenerationOfCredentialWithLongExpiration (model bad relied) () := by
  rw [defect_iff]
  exact ⟨Or.inr (List.mem_singleton_self _), by decide⟩

theorem receipt_is_not_generation_or_reliance :
    evaluate .unchecked environment state receipt = (state, .completed bad received) ∧
    ¬ GenerationOfCredentialWithLongExpiration (model bad received) () := by
  refine ⟨rfl, ?_⟩
  rw [defect_iff]
  simp [received]

theorem remaining_time_does_not_reset_original_issuance :
    evaluate .remaining environment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 100 200)] }, .completed bad relied) ∧
    200 - 195 ≤ (10 : Nat) ∧ GenerationOfCredentialWithLongExpiration (model bad relied) () :=
  ⟨rfl, by decide, reliance_is_1472⟩

theorem report_does_not_repair_lifetime :
    evaluate .reportOnly environment state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] },
        .completed bad { generated with reportedCompliant := true }) ∧
    GenerationOfCredentialWithLongExpiration (model bad { generated with reportedCompliant := true }) () := by
  refine ⟨rfl, ?_⟩
  exact generation_is_1472

theorem checked_rejects_long_generation :
    evaluate .checked environment state request = (state, .completed bad denied) := rfl

theorem checked_rejects_long_reliance :
    evaluate .checked environment state reliance = (state, .completed bad denied) := rfl

theorem checked_preserves_legal_generation :
    evaluate .checked legalEnvironment state request =
      ({ state with generated := state.generated ++ [(key, .finite 190 200)] },
        .completed legal ⟨true, [.generated key (.finite 190 200)], true⟩) := rfl

theorem checked_preserves_legal_reliance :
    evaluate .checked legalEnvironment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 190 200)] },
        .completed legal ⟨true, [.relied key (.finite 190 200)], true⟩) := rfl

theorem actual_policy_changes_classification :
    evaluate .checked { environment with maxima := some [(key, 100)] } state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] },
        .completed ⟨key, .bounded 100 200 100⟩ ⟨true, [.generated key (.finite 100 200)], true⟩) := rfl

theorem zero_period_is_known_and_bounded :
    evaluate .checked ⟨some [(key, some (.finite 0 0))], some [(key, 0)], none⟩ state request =
      ({ state with generated := state.generated ++ [(key, .finite 0 0)] },
        .completed ⟨key, .bounded 0 0 0⟩ ⟨true, [.generated key (.finite 0 0)], true⟩) := rfl

theorem checked_needs_no_current_clock :
    evaluate .checked { legalEnvironment with now := none } state request =
      evaluate .checked legalEnvironment state request := rfl

abbrev neverEnvironment : Environment := ⟨some [(key, some .never)], none, none⟩
abbrev neverKnown : Known := ⟨key, .never⟩
abbrev neverGenerated : Observation := ⟨true, [.generated key .never], false⟩

theorem known_nonexpiration_is_1472 :
    evaluate .unchecked neverEnvironment state request =
      ({ state with generated := state.generated ++ [(key, .never)] }, .completed neverKnown neverGenerated) ∧
    GenerationOfCredentialWithLongExpiration (model neverKnown neverGenerated) () := by
  refine ⟨rfl, ?_⟩
  rw [defect_iff]
  exact ⟨Or.inl (List.mem_singleton_self _), True.intro⟩

theorem checked_rejects_known_nonexpiration :
    evaluate .checked neverEnvironment state request = (state, .completed neverKnown denied) := rfl

theorem deny_all_loses_legal_generation :
    evaluate .denyAll legalEnvironment state request =
      (state, .completed legal ⟨false, [], true⟩) ∧
    (evaluate .denyAll legalEnvironment state request).1 ≠
      (evaluate .checked legalEnvironment state request).1 := by
  exact ⟨rfl, by decide⟩

theorem no_events_report_is_not_generation :
    ¬ GenerationOfCredentialWithLongExpiration (model bad ⟨true, [], true⟩) () :=
  no_events_excludes_1472 _ _ _

theorem other_incarnation_event_is_not_same_credential :
    ¬ GenerationOfCredentialWithLongExpiration
      (model bad ⟨true, [.generated (10, 7, 1) (.finite 100 200)], false⟩) () := by
  rw [defect_iff]
  simp [bad, key]

theorem unknown_registry_retains_error (history) :
    execute .checked { environment with lifetimes := none } state request history =
      ((state, .unavailable .unknownLifetimes request), history ++ [⟨55, .unavailable .unknownLifetimes⟩]) := rfl

theorem unknown_lifetime_is_not_nonexpiration (history) :
    execute .unchecked { environment with lifetimes := some [(key, none)] } state request history =
      ((state, .unavailable .unknownLifetime request), history ++ [⟨55, .unavailable .unknownLifetime⟩]) := rfl

theorem inverted_interval_is_not_zero_duration (history) :
    execute .checked { environment with lifetimes := some [(key, some (.finite 200 100))] }
      state request history =
      ((state, .unavailable .invertedInterval request), history ++ [⟨55, .unavailable .invertedInterval⟩]) := rfl

theorem unknown_policy_is_not_unbounded (history) :
    execute .checked { environment with maxima := none } state request history =
      ((state, .unavailable .unknownMaxima request), history ++ [⟨55, .unavailable .unknownMaxima⟩]) := rfl

theorem duplicate_lifetime_is_ambiguous_even_if_equal (history) :
    execute .checked { environment with lifetimes := some [(key, some .never), (key, some .never)] }
      state request history =
      ((state, .unavailable .ambiguousLifetime request), history ++ [⟨55, .unavailable .ambiguousLifetime⟩]) := rfl

theorem duplicate_policy_is_ambiguous_even_if_equal (history) :
    execute .checked { environment with maxima := some [(key, 10), (key, 10)] } state request history =
      ((state, .unavailable .ambiguousMaximum request), history ++ [⟨55, .unavailable .ambiguousMaximum⟩]) := rfl

theorem other_snapshot_is_not_substituted (history) :
    execute .checked { environment with lifetimes := some [((9, 7, 2), some (.finite 190 200))] }
      state request history =
      ((state, .unavailable .missingLifetime request), history ++ [⟨55, .unavailable .missingLifetime⟩]) := rfl

theorem other_incarnation_is_not_substituted (history) :
    execute .checked { environment with lifetimes := some [((10, 7, 1), some (.finite 190 200))] }
      state request history =
      ((state, .unavailable .missingLifetime request), history ++ [⟨55, .unavailable .missingLifetime⟩]) := rfl

theorem other_policy_key_is_not_substituted (history) :
    execute .checked { environment with maxima := some [((10, 7, 1), 10)] } state request history =
      ((state, .unavailable .missingMaximum request), history ++ [⟨55, .unavailable .missingMaximum⟩]) := rfl

theorem remaining_clock_failure_is_audited (history) :
    execute .remaining { environment with now := none } state reliance history =
      ((state, .unavailable .unknownClock reliance), history ++ [⟨55, .unavailable .unknownClock⟩]) := rfl

end CWE.CredentialLifetimeExamples
