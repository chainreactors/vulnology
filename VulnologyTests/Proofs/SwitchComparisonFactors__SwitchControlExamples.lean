import Vulnology.CWE.SwitchComparisonFactors
import VulnologyExamples.SwitchControlExamples

namespace VulnologyTests.Proofs.SwitchComparisonFactors__SwitchControlExamples

theorem case_478_and_1023_reached_selector_without_context_check : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in MissingDefaultCase (staticModel missingDefault) () ∧ ComparisonWithMissingFactors ((observations false).comparisonAt approved missingDefault) (⟨17, some 2, some 0⟩ : Request)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in by
  refine ⟨missing_default_is_478, ?_⟩
  apply missingDefault_omits_a_required_factor_on_reached_dispatch (event := ⟨[], [], 0⟩) (factor := true) (result := false) missing_default_is_478
  · rfl
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨false, true, by decide, trivial, trivial⟩
  · trivial
  · change ¬ (true = false ∨ false = true)
    decide

theorem case_478_context_checked_outside_default : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in MissingDefaultCase (staticModel missingDefault) () ∧ ¬ ComparisonWithMissingFactors ((observations true).comparisonAt approved missingDefault) (⟨17, some 2, some 0⟩ : Request)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in by
  refine ⟨missing_default_is_478, allRequiredFactors_exclude_missingComparisonFactors ?_⟩
  intro factor _
  exact Or.inl (Or.inr rfl)

theorem case_478_unreached_switch_has_no_factor_comparison : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in MissingDefaultCase (staticModel deadDefault) () ∧ ¬ ComparisonWithMissingFactors ((observations false).comparisonAt approved deadDefault) (⟨17, some 2, some 0⟩ : Request)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlProtocol.DefaultFactorExamples CWE.SwitchControlExamples in by
  refine ⟨dead_default_still_478, ?_⟩
  rintro ⟨⟨_, _, ⟨_, event, ran⟩, _⟩, _⟩
  cases ran

end VulnologyTests.Proofs.SwitchComparisonFactors__SwitchControlExamples
