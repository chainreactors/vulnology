import VulnologyExamples.PasswordAgingExamples

namespace VulnologyTests.Proofs.PasswordAgingExamples

theorem password_aging_missing_mechanism_without_login : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in NotUsingPasswordAging (model request .password false none 10) request.snapshot ∧
      run .missing (environment absentMechanism) request = .ok true
) :=
CWE.PasswordAgingExamples.missing_mechanism_without_login

theorem password_aging_known_mechanism_excludes_missing : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ (period : Option Nat) (maximum : Nat),
¬ NotUsingPasswordAging (model request .password true period maximum) request.snapshot
) :=
CWE.PasswordAgingExamples.known_mechanism_excludes_missing

theorem password_aging_unknown_period_does_not_block_missing : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ (period : Option PeriodObservation) (criteria : Option (List (Key × Criterion))),
run .missing {environment absentMechanism with
      observations := some [(request.key, ⟨some .password, some false, period⟩)]
      criteria := criteria} request = .ok true
) :=
CWE.PasswordAgingExamples.unknown_period_does_not_block_missing

theorem password_aging_known_nonpassword_skips_irrelevant_fields : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing (environment ⟨some .cryptographicKey, none, none⟩) request = .ok false ∧
    run .long {environment ⟨some .other, none, none⟩ with criteria := none} request = .ok false
) :=
CWE.PasswordAgingExamples.known_nonpassword_skips_irrelevant_fields

theorem password_aging_unknown_mechanism_is_error_not_known_absence : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing (environment ⟨some .password, none, none⟩) request = .error .unknownMechanism ∧
    run .missing (environment absentMechanism) request = .ok true
) :=
CWE.PasswordAgingExamples.unknown_mechanism_is_error_not_known_absence

theorem password_aging_unknown_kind_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing (environment ⟨none, some false, none⟩) request = .error .unknownKind ∧
    run .long (environment ⟨none, some true, some (.finite 40)⟩) request = .error .unknownKind
) :=
CWE.PasswordAgingExamples.unknown_kind_is_error

theorem password_aging_actual_long_period_without_expiry : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in LongPasswordAgingExpiration (model request .password true (some 40) 10) request.snapshot ∧
      run .long (environment managedLong) request = .ok true
) :=
CWE.PasswordAgingExamples.actual_long_period_without_expiry

theorem password_aging_equal_bound_excludes_long : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long (environment ⟨some .password, some true, some (.finite 10)⟩) request = .ok false ∧
    ¬ LongPasswordAgingExpiration (model request .password true (some 10) 10) request.snapshot
) :=
CWE.PasswordAgingExamples.equal_bound_excludes_long

theorem password_aging_shorter_period_excludes_long : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long (environment ⟨some .password, some true, some (.finite 9)⟩) request = .ok false ∧
    ¬ LongPasswordAgingExpiration (model request .password true (some 9) 10) request.snapshot
) :=
CWE.PasswordAgingExamples.shorter_period_excludes_long

theorem password_aging_missing_mechanism_skips_period_and_criterion : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ (period : Option PeriodObservation) (criteria : Option (List (Key × Criterion))),
run .long {environment absentMechanism with
      observations := some [(request.key, ⟨some .password, some false, period⟩)]
      criteria := criteria} request = .ok false
) :=
CWE.PasswordAgingExamples.missing_mechanism_skips_period_and_criterion

theorem password_aging_known_absent_period_excludes_long : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment ⟨some .password, some true, some .absent⟩ with criteria := none}
      request = .ok false
) :=
CWE.PasswordAgingExamples.known_absent_period_excludes_long

theorem password_aging_unknown_period_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long (environment ⟨some .password, some true, none⟩) request = .error .unknownPeriod
) :=
CWE.PasswordAgingExamples.unknown_period_is_error

theorem password_aging_unsupported_period_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long (environment ⟨some .password, some true, some .unsupported⟩) request =
      .error .unsupportedPeriod
) :=
CWE.PasswordAgingExamples.unsupported_period_is_error

theorem password_aging_unknown_criterion_table_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := none} request = .error .unknownCriteria
) :=
CWE.PasswordAgingExamples.unknown_criterion_table_is_error

theorem password_aging_missing_exact_criterion_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := some []} request = .error .missingCriterion
) :=
CWE.PasswordAgingExamples.missing_exact_criterion_is_error

theorem password_aging_duplicate_criterion_even_same_value_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with
      criteria := some [(request.key, ⟨10⟩), (request.key, ⟨10⟩)]} request =
        .error .ambiguousCriterion
) :=
CWE.PasswordAgingExamples.duplicate_criterion_even_same_value_is_error

theorem password_aging_zero_period_only_excludes_two_leaves : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing (environment ⟨some .password, some true, some (.finite 0)⟩) request = .ok false ∧
    run .long (environment ⟨some .password, some true, some (.finite 0)⟩) request = .ok false
) :=
CWE.PasswordAgingExamples.zero_period_only_excludes_two_leaves

theorem password_aging_modern_policy_distinguishes_literal_from_relevant : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in NotUsingPasswordAging (model request .password false none 10) request.snapshot ∧
    ¬ (policyView request false).RelevantMissing
      (model request .password false none 10) request.snapshot ∧
    run .relevantMissing {environment absentMechanism with relevance := some [(request.key, false)]}
      request = .ok false
) :=
CWE.PasswordAgingExamples.modern_policy_distinguishes_literal_from_relevant

theorem password_aging_unknown_relevance_table_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .relevantMissing {environment absentMechanism with relevance := none} request =
      .error .unknownRelevance
) :=
CWE.PasswordAgingExamples.unknown_relevance_table_is_error

theorem password_aging_missing_relevance_row_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .relevantLong {environment managedLong with relevance := some []} request =
      .error .missingRelevance
) :=
CWE.PasswordAgingExamples.missing_relevance_row_is_error

theorem password_aging_duplicate_relevance_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .relevantMissing {environment absentMechanism with
      relevance := some [(request.key, false), (request.key, false)]} request =
        .error .ambiguousRelevance
) :=
CWE.PasswordAgingExamples.duplicate_relevance_is_error

theorem password_aging_relevant_long_includes_literal : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in (policyView request true).RelevantLong
      (model request .password true (some 40) 10) request.snapshot ∧
    LongPasswordAgingExpiration (model request .password true (some 40) 10) request.snapshot ∧
    run .relevantLong (environment managedLong) request = .ok true
) :=
CWE.PasswordAgingExamples.relevant_long_includes_literal

theorem password_aging_unknown_observation_table_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing {environment absentMechanism with observations := none} request =
      .error .unknownObservations
) :=
CWE.PasswordAgingExamples.unknown_observation_table_is_error

theorem password_aging_missing_observation_row_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing {environment absentMechanism with observations := some []} request =
      .error .missingObservation
) :=
CWE.PasswordAgingExamples.missing_observation_row_is_error

theorem password_aging_duplicate_observation_even_same_value_is_error : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing {environment absentMechanism with
      observations := some [(request.key, absentMechanism), (request.key, absentMechanism)]}
        request = .error .ambiguousObservation
) :=
CWE.PasswordAgingExamples.duplicate_observation_even_same_value_is_error

theorem password_aging_other_subject_does_not_supply_mechanism_or_period : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .missing {environment absentMechanism with observations := some [
      ((7, 12, 13, 17), managedLong), (request.key, absentMechanism)]} request = .ok true ∧
    run .long {environment managedLong with criteria := some [((7, 12, 13, 17), ⟨10⟩)]}
      request = .error .missingCriterion
) :=
CWE.PasswordAgingExamples.other_subject_does_not_supply_mechanism_or_period

theorem password_aging_stale_snapshot_does_not_supply_criterion : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := some [((6, 11, 13, 17), ⟨10⟩)]}
      request = .error .missingCriterion
) :=
CWE.PasswordAgingExamples.stale_snapshot_does_not_supply_criterion

theorem password_aging_new_incarnation_does_not_reuse_old_criterion : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := some [((7, 11, 13, 16), ⟨10⟩)]}
      request = .error .missingCriterion
) :=
CWE.PasswordAgingExamples.new_incarnation_does_not_reuse_old_criterion

theorem password_aging_another_credential_slot_does_not_supply_criterion : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .long {environment managedLong with criteria := some [((7, 11, 14, 17), ⟨10⟩)]}
      request = .error .missingCriterion
) :=
CWE.PasswordAgingExamples.another_credential_slot_does_not_supply_criterion

theorem password_aging_successful_binding_retains_exact_original_row : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ {Value : Type}
    (unknownTable missing ambiguous : Failure) (target : Request)
    (entries : List (Key × Value)) (value : Value)
    (_actual : readBinding unknownTable missing ambiguous target (some entries) = .ok value),
entries.filter (fun row => row.1 == target.key) = [(target.key, value)] ∧
      (target.key, value) ∈ entries
) :=
CWE.PasswordAgingExamples.successful_binding_retains_exact_original_row

theorem password_aging_known_irrelevance_skips_literal_unknowns : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in run .relevantMissing {environment absentMechanism with
      observations := none, relevance := some [(request.key, false)]} request = .ok false ∧
    run .relevantLong {environment managedLong with
      observations := none, relevance := some [(request.key, false)]} request = .ok false
) :=
CWE.PasswordAgingExamples.known_irrelevance_skips_literal_unknowns

theorem password_aging_audit_retains_exact_result_and_arbitrary_history : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ (query : Query) (inputs : Environment) (target : Request) (history : List Audit),
(execute query inputs target history).1 = run query inputs target ∧
    (execute query inputs target history).2 =
      history ++ [⟨target.occurrence, summarize query (run query inputs target)⟩]
) :=
CWE.PasswordAgingExamples.audit_retains_exact_result_and_arbitrary_history

theorem password_aging_error_audit_retains_reason : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in ∀ (history : List Audit),
(execute .long (environment ⟨some .password, some true, none⟩) request history).2 =
      history ++ [⟨51, ⟨.long, .error .unknownPeriod⟩⟩] ∧
    (execute .long (environment ⟨some .password, some true, some .absent⟩) request history).2 =
      history ++ [⟨51, ⟨.long, .classified false⟩⟩]
) :=
CWE.PasswordAgingExamples.error_audit_retains_reason

theorem password_aging_one_product_can_have_missing_and_long_contexts : (
open CWE CWE.PasswordAgingProtocol CWE.PasswordAgingExamples in NotUsingPasswordAging twoContexts false ∧ LongPasswordAgingExpiration twoContexts true
) :=
CWE.PasswordAgingExamples.one_product_can_have_missing_and_long_contexts

end VulnologyTests.Proofs.PasswordAgingExamples
