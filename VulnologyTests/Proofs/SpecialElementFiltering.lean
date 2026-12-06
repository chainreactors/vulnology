import Vulnology.Mod.SpecialElementFiltering

namespace VulnologyTests.Proofs.SpecialElementFiltering

theorem filter_only_one : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in OnlyOneInstanceFiltered (instances stripOne) pair
) :=
CWE.FilteringExamples.exactly_one_filtered

theorem filter_some_instances : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in PartialMultipleInstanceFiltering (instances stripOne) pair
) :=
CWE.FilteringExamples.some_instances_filtered

theorem filter_original_remains : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances stripOne) pair
) :=
CWE.FilteringExamples.original_instance_survives

theorem filter_incomplete : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteSpecialElementFiltering (filtering stripOne) pair
) :=
CWE.FilteringExamples.source_filtering_incomplete

theorem filter_improper : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering (filtering stripOne) pair
) :=
CWE.FilteringExamples.filtering_is_improper

theorem filter_neutralization_attribution : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementNeutralization (filtering stripOne).elements pair
) :=
CWE.FilteringExamples.filtering_changes_interpretation

theorem filter_two_removed : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in PartialMultipleInstanceFiltering (instances stripTwo) triple
) :=
CWE.FilteringExamples.two_filtered_one_remains

theorem filter_two_not_one : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ OnlyOneInstanceFiltered (instances stripTwo) triple
) :=
CWE.FilteringExamples.two_filtered_is_not_only_one

theorem filter_separated_instances : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in PartialMultipleInstanceFiltering (instances stripOne) [.separator, .literal 7, .separator]
) :=
CWE.FilteringExamples.separated_instances_also_incomplete

theorem filter_missing_improper : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering absentFilter pair
) :=
CWE.FilteringExamples.missing_filter_is_improper

theorem filter_missing_not_incomplete : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ IncompleteSpecialElementFiltering absentFilter pair
) :=
CWE.FilteringExamples.missing_filter_is_not_incomplete

theorem filter_unsent : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ ImproperSpecialElementFiltering unsent pair
) :=
CWE.FilteringExamples.unsent_result_is_not_a_filtering_boundary_defect

theorem filter_unchanged_instances : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances id) pair
) :=
CWE.FilteringExamples.unchanged_instances_are_incomplete

theorem filter_unchanged_not_partial : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ PartialMultipleInstanceFiltering (instances id) pair
) :=
CWE.FilteringExamples.unchanged_instances_are_not_partial_filtering

theorem filter_created_syntax : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteSpecialElementFiltering (filtering recreate) pair
) :=
CWE.FilteringExamples.newly_created_syntax_is_incomplete

theorem filter_created_not_surviving : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ IncompleteInstanceFiltering (instances recreate) pair
) :=
CWE.FilteringExamples.newly_created_syntax_is_not_a_surviving_instance

theorem filter_single_available : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ¬ ImproperSpecialElementFiltering (filtering stripOne) [.separator]
) :=
CWE.FilteringExamples.one_available_instance_is_completely_filtered

theorem filter_all_removes_every_instance : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ∀ wire occurrence, ¬ (Symbol.separator, occurrence) ∈ stripAll wire
) :=
CWE.FilteringExamples.stripAll_removes_separator

theorem filter_all_preserves_payload : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ∀ wire, parse ((stripAll wire).map Prod.fst) = [payload (wire.map Prod.fst)]
) :=
CWE.FilteringExamples.stripAll_preserves_payload

theorem filter_all_inputs_safe : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ∀ input, ¬ ImproperSpecialElementFiltering (filtering stripAll) input
) :=
CWE.FilteringExamples.complete_filter_all_inputs_safe

theorem filter_all_subtypes_safe : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ∀ input, ¬ IncompleteSpecialElementFiltering (filtering stripAll) input ∧ ¬ IncompleteInstanceFiltering (instances stripAll) input ∧ ¬ PartialMultipleInstanceFiltering (instances stripAll) input ∧ ¬ OnlyOneInstanceFiltered (instances stripAll) input
) :=
CWE.FilteringExamples.complete_filter_excludes_all_subtypes

theorem case_790_to_138 : (
open CWE in ∀ {I W M : Type} {f : SpecialElementFiltering I W M} {i : I}, ImproperSpecialElementFiltering f i → ImproperSpecialElementNeutralization f.elements i
) :=
open CWE in improperFiltering_implies_improperSpecialElementNeutralization

theorem case_138_without_790 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementNeutralization unsent.elements pair ∧ ¬ ImproperSpecialElementFiltering unsent pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ⟨filtering_changes_interpretation, unsent_result_is_not_a_filtering_boundary_defect⟩

theorem case_791_to_790 : (
open CWE in ∀ {I W M : Type} {f : SpecialElementFiltering I W M} {i : I}, IncompleteSpecialElementFiltering f i → ImproperSpecialElementFiltering f i
) :=
open CWE in incompleteFiltering_implies_improperFiltering

theorem case_790_without_791 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering absentFilter pair ∧ ¬ IncompleteSpecialElementFiltering absentFilter pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ⟨missing_filter_is_improper, missing_filter_is_not_incomplete⟩

theorem case_792_to_791 : (
open CWE in ∀ {I W M O E : Type} {f : FilteringInstances I W M O E} {i : I}, IncompleteInstanceFiltering f i → IncompleteSpecialElementFiltering f.filtering i
) :=
open CWE in incompleteInstances_imply_incompleteFiltering

theorem case_791_without_792 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteSpecialElementFiltering (instances recreate).filtering pair ∧ ¬ IncompleteInstanceFiltering (instances recreate) pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ⟨newly_created_syntax_is_incomplete, newly_created_syntax_is_not_a_surviving_instance⟩

theorem case_793_to_792 : (
open CWE in ∀ {I W M O E : Type} {f : FilteringInstances I W M O E} {i : I}, OnlyOneInstanceFiltered f i → IncompleteInstanceFiltering f i
) :=
open CWE in fun h => partialMultipleInstances_imply_incompleteInstances (onlyOneFiltered_implies_partialMultipleInstances h)

theorem case_792_without_793 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances stripTwo) triple ∧ ¬ OnlyOneInstanceFiltered (instances stripTwo) triple
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ⟨partialMultipleInstances_imply_incompleteInstances two_filtered_one_remains, two_filtered_is_not_only_one⟩

theorem case_794_to_792 : (
open CWE in ∀ {I W M O E : Type} {f : FilteringInstances I W M O E} {i : I}, PartialMultipleInstanceFiltering f i → IncompleteInstanceFiltering f i
) :=
open CWE in partialMultipleInstances_imply_incompleteInstances

theorem case_792_without_794 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances id) pair ∧ ¬ PartialMultipleInstanceFiltering (instances id) pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ⟨unchanged_instances_are_incomplete, unchanged_instances_are_not_partial_filtering⟩

end VulnologyTests.Proofs.SpecialElementFiltering
