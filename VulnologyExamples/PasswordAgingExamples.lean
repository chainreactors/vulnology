import Vulnology.CWE.CredentialUse
import Vulnology.Theories.CheckedInputProperties
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Mod.PasswordAgingModel
import Vulnology.CWE.PasswordAgingPolicyView
import Vulnology.CWE.PasswordAgingProtocol

/-! Thirty-four finite boundary examples/general properties. The declared
maximum 10 and periods 0/9/10/40 use fixture ticks, not a universal password
policy. These are configuration observations, with no clock, login, actual
expiry, strength, storage or password-change machine. Temporal execution and
actual change-event bridges remain explicitly deferred. -/
namespace CWE.PasswordAgingExamples

open PasswordAgingProtocol

abbrev request : Request := ⟨51, 7, 11, 13, 17⟩

abbrev absentMechanism : Observation := ⟨some .password, some false, none⟩
abbrev managedLong : Observation := ⟨some .password, some true, some (.finite 40)⟩

def environment (observed : Observation) : Environment := {
  observations := some [(request.key, observed)]
  criteria := some [(request.key, ⟨10⟩)]
  relevance := some [(request.key, true)] }

def policyView (target : Request) (relevance : Bool) :
    PasswordAgingPolicyView Nat Nat (Nat × Nat) where
  agingRelevant context subject credential :=
    context = target.snapshot ∧ subject = target.subject ∧
      credential = (target.credential, target.incarnation) ∧ relevance = true

/-- No successful login or age fact is supplied or needed. -/
theorem missing_mechanism_without_login :
    NotUsingPasswordAging (model request .password false none 10) request.snapshot ∧
      run .missing (environment absentMechanism) request = .ok true := by
  exact ⟨(model_missing_iff request .password false none 10).2 ⟨rfl, by decide⟩, rfl⟩

theorem known_mechanism_excludes_missing (period : Option Nat) (maximum : Nat) :
    ¬ NotUsingPasswordAging (model request .password true period maximum) request.snapshot := by
  intro impossible
  exact ((model_missing_iff request .password true period maximum).1 impossible).2 rfl

/-- Unknown or unsupported period/criterion fields do not block this phase. -/
theorem unknown_period_does_not_block_missing
    (period : Option PeriodObservation) (criteria : Option (List (Key × Criterion))) :
    run .missing {environment absentMechanism with
      observations := some [(request.key, ⟨some .password, some false, period⟩)]
      criteria := criteria} request = .ok true := rfl

theorem known_nonpassword_skips_irrelevant_fields :
    run .missing (environment ⟨some .cryptographicKey, none, none⟩) request = .ok false ∧
    run .long {environment ⟨some .other, none, none⟩ with criteria := none} request = .ok false :=
  ⟨rfl, rfl⟩

theorem unknown_mechanism_is_error_not_known_absence :
    run .missing (environment ⟨some .password, none, none⟩) request = .error .unknownMechanism ∧
    run .missing (environment absentMechanism) request = .ok true := ⟨rfl, rfl⟩

theorem unknown_kind_is_error :
    run .missing (environment ⟨none, some false, none⟩) request = .error .unknownKind ∧
    run .long (environment ⟨none, some true, some (.finite 40)⟩) request = .error .unknownKind :=
  ⟨rfl, rfl⟩

/-- The configuration is already excessive before any actual expiry. -/
theorem actual_long_period_without_expiry :
    LongPasswordAgingExpiration (model request .password true (some 40) 10) request.snapshot ∧
      run .long (environment managedLong) request = .ok true := by
  exact ⟨(model_long_iff request .password true (some 40) 10).2
    ⟨rfl, rfl, 40, rfl, by decide⟩, rfl⟩

theorem equal_bound_excludes_long :
    run .long (environment ⟨some .password, some true, some (.finite 10)⟩) request = .ok false ∧
    ¬ LongPasswordAgingExpiration (model request .password true (some 10) 10) request.snapshot := by
  refine ⟨rfl, ?_⟩
  intro excessive
  obtain ⟨_, _, ticks, same, tooLong⟩ :=
    (model_long_iff request .password true (some 10) 10).1 excessive
  have equal : 10 = ticks := Option.some.inj same
  subst ticks
  exact Nat.lt_irrefl 10 tooLong

theorem shorter_period_excludes_long :
    run .long (environment ⟨some .password, some true, some (.finite 9)⟩) request = .ok false ∧
    ¬ LongPasswordAgingExpiration (model request .password true (some 9) 10) request.snapshot := by
  refine ⟨rfl, ?_⟩
  intro excessive
  obtain ⟨_, _, ticks, same, tooLong⟩ :=
    (model_long_iff request .password true (some 9) 10).1 excessive
  have equal : 9 = ticks := Option.some.inj same
  subst ticks
  exact (by decide : ¬ (10 : Nat) < 9) tooLong

theorem missing_mechanism_skips_period_and_criterion
    (period : Option PeriodObservation) (criteria : Option (List (Key × Criterion))) :
    run .long {environment absentMechanism with
      observations := some [(request.key, ⟨some .password, some false, period⟩)]
      criteria := criteria} request = .ok false := rfl

theorem known_absent_period_excludes_long :
    run .long {environment ⟨some .password, some true, some .absent⟩ with criteria := none}
      request = .ok false := rfl

theorem unknown_period_is_error :
    run .long (environment ⟨some .password, some true, none⟩) request = .error .unknownPeriod := rfl

theorem unsupported_period_is_error :
    run .long (environment ⟨some .password, some true, some .unsupported⟩) request =
      .error .unsupportedPeriod := rfl

theorem unknown_criterion_table_is_error :
    run .long {environment managedLong with criteria := none} request = .error .unknownCriteria := rfl

theorem missing_exact_criterion_is_error :
    run .long {environment managedLong with criteria := some []} request = .error .missingCriterion := rfl

theorem duplicate_criterion_even_same_value_is_error :
    run .long {environment managedLong with
      criteria := some [(request.key, ⟨10⟩), (request.key, ⟨10⟩)]} request =
        .error .ambiguousCriterion := rfl

/-- Zero only excludes these two leaves; it proves no usability or global
security property and supplies no actual expiry execution. -/
theorem zero_period_only_excludes_two_leaves :
    run .missing (environment ⟨some .password, some true, some (.finite 0)⟩) request = .ok false ∧
    run .long (environment ⟨some .password, some true, some (.finite 0)⟩) request = .ok false :=
  ⟨rfl, rfl⟩

theorem modern_policy_distinguishes_literal_from_relevant :
    NotUsingPasswordAging (model request .password false none 10) request.snapshot ∧
    ¬ (policyView request false).RelevantMissing
      (model request .password false none 10) request.snapshot ∧
    run .relevantMissing {environment absentMechanism with relevance := some [(request.key, false)]}
      request = .ok false := by
  refine ⟨missing_mechanism_without_login.1, ?_, rfl⟩
  intro applicable
  exact Bool.noConfusion applicable.1.2.2.2

theorem unknown_relevance_table_is_error :
    run .relevantMissing {environment absentMechanism with relevance := none} request =
      .error .unknownRelevance := rfl

theorem missing_relevance_row_is_error :
    run .relevantLong {environment managedLong with relevance := some []} request =
      .error .missingRelevance := rfl

theorem duplicate_relevance_is_error :
    run .relevantMissing {environment absentMechanism with
      relevance := some [(request.key, false), (request.key, false)]} request =
        .error .ambiguousRelevance := rfl

theorem relevant_long_includes_literal :
    (policyView request true).RelevantLong
      (model request .password true (some 40) 10) request.snapshot ∧
    LongPasswordAgingExpiration (model request .password true (some 40) 10) request.snapshot ∧
    run .relevantLong (environment managedLong) request = .ok true := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, actual_long_period_without_expiry.1⟩,
    actual_long_period_without_expiry.1, rfl⟩

theorem unknown_observation_table_is_error :
    run .missing {environment absentMechanism with observations := none} request =
      .error .unknownObservations := rfl

theorem missing_observation_row_is_error :
    run .missing {environment absentMechanism with observations := some []} request =
      .error .missingObservation := rfl

theorem duplicate_observation_even_same_value_is_error :
    run .missing {environment absentMechanism with
      observations := some [(request.key, absentMechanism), (request.key, absentMechanism)]}
        request = .error .ambiguousObservation := rfl

theorem other_subject_does_not_supply_mechanism_or_period :
    run .missing {environment absentMechanism with observations := some [
      ((7, 12, 13, 17), managedLong), (request.key, absentMechanism)]} request = .ok true ∧
    run .long {environment managedLong with criteria := some [((7, 12, 13, 17), ⟨10⟩)]}
      request = .error .missingCriterion := ⟨rfl, rfl⟩

theorem stale_snapshot_does_not_supply_criterion :
    run .long {environment managedLong with criteria := some [((6, 11, 13, 17), ⟨10⟩)]}
      request = .error .missingCriterion := rfl

theorem new_incarnation_does_not_reuse_old_criterion :
    run .long {environment managedLong with criteria := some [((7, 11, 13, 16), ⟨10⟩)]}
      request = .error .missingCriterion := rfl

theorem another_credential_slot_does_not_supply_criterion :
    run .long {environment managedLong with criteria := some [((7, 11, 14, 17), ⟨10⟩)]}
      request = .error .missingCriterion := rfl

theorem successful_binding_retains_exact_original_row {Value : Type}
    (unknownTable missing ambiguous : Failure) (target : Request)
    (entries : List (Key × Value)) (value : Value)
    (actual : readBinding unknownTable missing ambiguous target (some entries) = .ok value) :
    entries.filter (fun row => row.1 == target.key) = [(target.key, value)] ∧
      (target.key, value) ∈ entries :=
  readBinding_success_exact unknownTable missing ambiguous target entries value actual

/-- A known irrelevant policy result does not claim the literal core false. -/
theorem known_irrelevance_skips_literal_unknowns :
    run .relevantMissing {environment absentMechanism with
      observations := none, relevance := some [(request.key, false)]} request = .ok false ∧
    run .relevantLong {environment managedLong with
      observations := none, relevance := some [(request.key, false)]} request = .ok false :=
  ⟨rfl, rfl⟩

theorem audit_retains_exact_result_and_arbitrary_history
    (query : Query) (inputs : Environment) (target : Request) (history : List Audit) :
    (execute query inputs target history).1 = run query inputs target ∧
    (execute query inputs target history).2 =
      history ++ [⟨target.occurrence, summarize query (run query inputs target)⟩] := by
  exact ⟨rfl, AuditedEvaluation.preserves_history
    (summarize query) target.occurrence (run query inputs target) history⟩

theorem error_audit_retains_reason (history : List Audit) :
    (execute .long (environment ⟨some .password, some true, none⟩) request history).2 =
      history ++ [⟨51, ⟨.long, .error .unknownPeriod⟩⟩] ∧
    (execute .long (environment ⟨some .password, some true, some .absent⟩) request history).2 =
      history ++ [⟨51, ⟨.long, .classified false⟩⟩] := ⟨rfl, rfl⟩

/-- One product may have separate contexts satisfying different leaves.
This does not contradict the same-context disjointness theorem. -/
def twoContexts : PasswordAging Bool Nat Nat Nat where
  inScope _ := True
  subject _ := 11
  credential context := if context then 17 else 13
  kind _ := .password
  mechanismInPlace context subject credential :=
    context = true ∧ subject = 11 ∧ credential = 17
  actualPeriod context subject credential ticks :=
    context = true ∧ subject = 11 ∧ credential = 17 ∧ ticks = 40
  tooLong context subject credential ticks :=
    context = true ∧ subject = 11 ∧ credential = 17 ∧ 10 < ticks

theorem one_product_can_have_missing_and_long_contexts :
    NotUsingPasswordAging twoContexts false ∧ LongPasswordAgingExpiration twoContexts true := by
  constructor
  · refine ⟨⟨trivial, rfl⟩, ?_⟩
    intro present
    exact Bool.noConfusion present.1
  · exact ⟨⟨trivial, rfl⟩, ⟨rfl, rfl, rfl⟩,
      40, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, by decide⟩⟩

end CWE.PasswordAgingExamples
