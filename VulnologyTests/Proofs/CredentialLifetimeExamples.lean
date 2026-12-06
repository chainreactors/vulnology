import VulnologyExamples.CredentialLifetimeExamples

namespace VulnologyTests.Proofs.CredentialLifetimeExamples

theorem case_1472_unchecked_generation_full_result : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .unchecked environment state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] }, .completed bad generated)
) :=
CWE.CredentialLifetimeExamples.unchecked_generation_full_result

theorem case_1472_unchecked_reliance_full_result : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .unchecked environment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 100 200)] }, .completed bad relied)
) :=
CWE.CredentialLifetimeExamples.unchecked_reliance_full_result

theorem case_1472_generation_is_1472 : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
GenerationOfCredentialWithLongExpiration (model bad generated) ()
) :=
CWE.CredentialLifetimeExamples.generation_is_1472

theorem case_1472_reliance_is_1472 : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
GenerationOfCredentialWithLongExpiration (model bad relied) ()
) :=
CWE.CredentialLifetimeExamples.reliance_is_1472

theorem case_1472_receipt_is_not_generation_or_reliance : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .unchecked environment state receipt = (state, .completed bad received) ∧
    ¬ GenerationOfCredentialWithLongExpiration (model bad received) ()
) :=
CWE.CredentialLifetimeExamples.receipt_is_not_generation_or_reliance

theorem case_1472_remaining_time_does_not_reset_original_issuance : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .remaining environment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 100 200)] }, .completed bad relied) ∧
    200 - 195 ≤ (10 : Nat) ∧ GenerationOfCredentialWithLongExpiration (model bad relied) ()
) :=
CWE.CredentialLifetimeExamples.remaining_time_does_not_reset_original_issuance

theorem case_1472_report_does_not_repair_lifetime : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .reportOnly environment state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] },
        .completed bad { generated with reportedCompliant := true }) ∧
    GenerationOfCredentialWithLongExpiration (model bad { generated with reportedCompliant := true }) ()
) :=
CWE.CredentialLifetimeExamples.report_does_not_repair_lifetime

theorem case_1472_checked_rejects_long_generation : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked environment state request = (state, .completed bad denied)
) :=
CWE.CredentialLifetimeExamples.checked_rejects_long_generation

theorem case_1472_checked_rejects_long_reliance : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked environment state reliance = (state, .completed bad denied)
) :=
CWE.CredentialLifetimeExamples.checked_rejects_long_reliance

theorem case_1472_checked_preserves_legal_generation : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked legalEnvironment state request =
      ({ state with generated := state.generated ++ [(key, .finite 190 200)] },
        .completed legal ⟨true, [.generated key (.finite 190 200)], true⟩)
) :=
CWE.CredentialLifetimeExamples.checked_preserves_legal_generation

theorem case_1472_checked_preserves_legal_reliance : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked legalEnvironment state reliance =
      ({ state with reliedOn := state.reliedOn ++ [(key, .finite 190 200)] },
        .completed legal ⟨true, [.relied key (.finite 190 200)], true⟩)
) :=
CWE.CredentialLifetimeExamples.checked_preserves_legal_reliance

theorem case_1472_actual_policy_changes_classification : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked { environment with maxima := some [(key, 100)] } state request =
      ({ state with generated := state.generated ++ [(key, .finite 100 200)] },
        .completed ⟨key, .bounded 100 200 100⟩ ⟨true, [.generated key (.finite 100 200)], true⟩)
) :=
CWE.CredentialLifetimeExamples.actual_policy_changes_classification

theorem case_1472_zero_period_is_known_and_bounded : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked ⟨some [(key, some (.finite 0 0))], some [(key, 0)], none⟩ state request =
      ({ state with generated := state.generated ++ [(key, .finite 0 0)] },
        .completed ⟨key, .bounded 0 0 0⟩ ⟨true, [.generated key (.finite 0 0)], true⟩)
) :=
CWE.CredentialLifetimeExamples.zero_period_is_known_and_bounded

theorem case_1472_checked_needs_no_current_clock : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked { legalEnvironment with now := none } state request =
      evaluate .checked legalEnvironment state request
) :=
CWE.CredentialLifetimeExamples.checked_needs_no_current_clock

theorem case_1472_known_nonexpiration_is_1472 : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .unchecked neverEnvironment state request =
      ({ state with generated := state.generated ++ [(key, .never)] }, .completed neverKnown neverGenerated) ∧
    GenerationOfCredentialWithLongExpiration (model neverKnown neverGenerated) ()
) :=
CWE.CredentialLifetimeExamples.known_nonexpiration_is_1472

theorem case_1472_checked_rejects_known_nonexpiration : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .checked neverEnvironment state request = (state, .completed neverKnown denied)
) :=
CWE.CredentialLifetimeExamples.checked_rejects_known_nonexpiration

theorem case_1472_deny_all_loses_legal_generation : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
evaluate .denyAll legalEnvironment state request =
      (state, .completed legal ⟨false, [], true⟩) ∧
    (evaluate .denyAll legalEnvironment state request).1 ≠
      (evaluate .checked legalEnvironment state request).1
) :=
CWE.CredentialLifetimeExamples.deny_all_loses_legal_generation

theorem case_1472_no_events_report_is_not_generation : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
¬ GenerationOfCredentialWithLongExpiration (model bad ⟨true, [], true⟩) ()
) :=
CWE.CredentialLifetimeExamples.no_events_report_is_not_generation

theorem case_1472_other_incarnation_event_is_not_same_credential : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
¬ GenerationOfCredentialWithLongExpiration
      (model bad ⟨true, [.generated (10, 7, 1) (.finite 100 200)], false⟩) ()
) :=
CWE.CredentialLifetimeExamples.other_incarnation_event_is_not_same_credential

theorem case_1472_unknown_registry_retains_error : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with lifetimes := none } state request history =
      ((state, .unavailable .unknownLifetimes request), history ++ [⟨55, .unavailable .unknownLifetimes⟩])
) :=
CWE.CredentialLifetimeExamples.unknown_registry_retains_error

theorem case_1472_unknown_lifetime_is_not_nonexpiration : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .unchecked { environment with lifetimes := some [(key, none)] } state request history =
      ((state, .unavailable .unknownLifetime request), history ++ [⟨55, .unavailable .unknownLifetime⟩])
) :=
CWE.CredentialLifetimeExamples.unknown_lifetime_is_not_nonexpiration

theorem case_1472_inverted_interval_is_not_zero_duration : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with lifetimes := some [(key, some (.finite 200 100))] }
      state request history =
      ((state, .unavailable .invertedInterval request), history ++ [⟨55, .unavailable .invertedInterval⟩])
) :=
CWE.CredentialLifetimeExamples.inverted_interval_is_not_zero_duration

theorem case_1472_unknown_policy_is_not_unbounded : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with maxima := none } state request history =
      ((state, .unavailable .unknownMaxima request), history ++ [⟨55, .unavailable .unknownMaxima⟩])
) :=
CWE.CredentialLifetimeExamples.unknown_policy_is_not_unbounded

theorem case_1472_duplicate_lifetime_is_ambiguous_even_if_equal : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with lifetimes := some [(key, some .never), (key, some .never)] }
      state request history =
      ((state, .unavailable .ambiguousLifetime request), history ++ [⟨55, .unavailable .ambiguousLifetime⟩])
) :=
CWE.CredentialLifetimeExamples.duplicate_lifetime_is_ambiguous_even_if_equal

theorem case_1472_duplicate_policy_is_ambiguous_even_if_equal : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with maxima := some [(key, 10), (key, 10)] } state request history =
      ((state, .unavailable .ambiguousMaximum request), history ++ [⟨55, .unavailable .ambiguousMaximum⟩])
) :=
CWE.CredentialLifetimeExamples.duplicate_policy_is_ambiguous_even_if_equal

theorem case_1472_other_snapshot_is_not_substituted : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with lifetimes := some [((9, 7, 2), some (.finite 190 200))] }
      state request history =
      ((state, .unavailable .missingLifetime request), history ++ [⟨55, .unavailable .missingLifetime⟩])
) :=
CWE.CredentialLifetimeExamples.other_snapshot_is_not_substituted

theorem case_1472_other_incarnation_is_not_substituted : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with lifetimes := some [((10, 7, 1), some (.finite 190 200))] }
      state request history =
      ((state, .unavailable .missingLifetime request), history ++ [⟨55, .unavailable .missingLifetime⟩])
) :=
CWE.CredentialLifetimeExamples.other_incarnation_is_not_substituted

theorem case_1472_other_policy_key_is_not_substituted : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .checked { environment with maxima := some [((10, 7, 1), 10)] } state request history =
      ((state, .unavailable .missingMaximum request), history ++ [⟨55, .unavailable .missingMaximum⟩])
) :=
CWE.CredentialLifetimeExamples.other_policy_key_is_not_substituted

theorem case_1472_remaining_clock_failure_is_audited : (
open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeExamples in
∀ history,
execute .remaining { environment with now := none } state reliance history =
      ((state, .unavailable .unknownClock reliance), history ++ [⟨55, .unavailable .unknownClock⟩])
) :=
CWE.CredentialLifetimeExamples.remaining_clock_failure_is_audited

theorem case_1472_checked_all_inputs_exclude_1472 : (
∀ environment state request known observation, (CWE.CredentialLifetimeRuntime.evaluate .checked environment state request).2 = .completed known observation → ¬ CWE.GenerationOfCredentialWithLongExpiration (CWE.CredentialLifetimeInterpretation.model known observation) ()
) :=
CWE.CredentialLifetimeInterpretation.checked_execution_excludes_1472

theorem case_1472_legal_operation_all_inputs_preserved : (
∀ environment state request known, CWE.CredentialLifetimeInput.admit environment request = .ok known → ¬ known.context.Violates → (CWE.CredentialLifetimeRuntime.evaluate .checked environment state request).1 = (CWE.CredentialLifetimeRuntime.applyOperation request.operation state known).1
) :=
CWE.CredentialLifetimeInterpretation.legal_operation_preserved

theorem case_1472_all_results_preserve_history : (
∀ program environment state request history, (CWE.CredentialLifetimeRuntime.execute program environment state request history).2 = history ++ [⟨request.occurrence, CWE.CredentialLifetimeRuntime.summarize (CWE.CredentialLifetimeRuntime.evaluate program environment state request)⟩]
) :=
CWE.CredentialLifetimeRuntime.audit_preserves_history

theorem case_1472_admission_errors_preserve_evidence : (
∀ program environment state request failure history, CWE.CredentialLifetimeInput.admit environment request = .error failure → CWE.CredentialLifetimeRuntime.execute program environment state request history = ((state, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.CredentialLifetimeInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.CredentialLifetimeExamples
