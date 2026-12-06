import Vulnology.CWE.DenylistComparisonFactors

namespace VulnologyTests.Proofs.DenylistComparisonFactors

theorem case_184_to_1023_only_omitted_key_represents_required_factor : (
open CWE in ∀ {Input Key Entity Result Factor : Type} {list : InputListProtection Input Key}
      {independent : FactorComparison Input Entity Result Factor}
      {tested : Input → Key → Prop} {represents : Input → Key → Factor → Prop}
      {input : Input} {factor : Factor} {result : Result},
    IncompleteDenylist list input →
    independent.comparison.Performed input result →
    independent.MultipleRequired input →
    (¬ list.validation.property input → independent.required input factor) →
    (∀ key, represents input key factor ↔ key = list.project input) →
    ¬ independent.examined input factor →
    ComparisonWithMissingFactors (withDenylistFactors list independent tested represents) input
) :=
@CWE.incompleteDenylist_omits_a_required_comparison_factor

theorem case_184_and_1023_list_comparison_omits_second_factor : (
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in IncompleteDenylist incomplete 10 ∧ ComparisonWithMissingFactors (rules false factorOf) 10
) :=
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in by
  refine ⟨unsafe_input_omitted, ?_⟩
  apply incompleteDenylist_omits_a_required_comparison_factor (factor := true) (result := true) unsafe_input_omitted
  · exact ⟨trivial, trivial, rfl⟩
  · exact ⟨false, true, by decide, trivial, trivial⟩
  · exact fun _ => trivial
  · intro key
    change (true = decide (key = 10)) ↔ key = 10
    simp [eq_comm]
  · change ¬ (true = false ∨ false = true)
    decide

theorem case_184_independent_check_examines_missing_factor : (
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in IncompleteDenylist incomplete 10 ∧ ¬ ComparisonWithMissingFactors (rules true factorOf) 10
) :=
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in by
  refine ⟨unsafe_input_omitted, allRequiredFactors_exclude_missingComparisonFactors ?_⟩
  intro factor _
  exact Or.inl (Or.inr rfl)

theorem case_184_listed_key_examines_the_same_factor : (
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in IncompleteDenylist incomplete 10 ∧ ¬ ComparisonWithMissingFactors (rules false (fun _ _ factor => factor = true)) 10
) :=
open CWE CWE.ListProtectionExamples CWE.DenylistFactorExamples in by
  refine ⟨unsafe_input_omitted, allRequiredFactors_exclude_missingComparisonFactors ?_⟩
  intro factor _
  cases factor with
  | false => exact Or.inl (Or.inl rfl)
  | true => exact Or.inr ⟨0, by decide, rfl, rfl⟩

end VulnologyTests.Proofs.DenylistComparisonFactors
