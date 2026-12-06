import Vulnology.Mod.FilterLocations

namespace VulnologyTests.Proofs.FilterLocations

theorem location_absolute_effect : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ∀ positions input, (absolute positions).ObeysLocations input (stripPositions positions input.zipIdx)
) :=
CWE.FilterLocationExamples.absolute_obeys_selection

theorem location_relative_effect : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ∀ offsets input, (relativeToEnd offsets).ObeysLocations input (stripAtEnd offsets input.zipIdx)
) :=
CWE.FilterLocationExamples.relative_obeys_selection

theorem location_absolute_missed : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in AbsolutePositionFiltering (absolute [0]) pair
) :=
CWE.FilterLocationExamples.first_position_misses_remaining

theorem location_relative_missed : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in MarkerRelativeFiltering (relativeToEnd [-1]) separated
) :=
CWE.FilterLocationExamples.end_marker_misses_first

theorem location_absolute_not_relative : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ¬ MarkerRelativeFiltering (absolute [0]) pair
) :=
CWE.FilterLocationExamples.first_position_is_not_marker_relative

theorem location_relative_not_absolute : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ¬ AbsolutePositionFiltering (relativeToEnd [-1]) separated
) :=
CWE.FilterLocationExamples.end_marker_is_not_absolute

theorem location_wrong_effect : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ¬ LocationLimitedFiltering wrongRule pair
) :=
CWE.FilterLocationExamples.location_label_cannot_replace_actual_effect

theorem location_selected_effect : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ∀ input, selectedFirst.ObeysLocations input (stripPositions [0] input.zipIdx)
) :=
CWE.FilterLocationExamples.selected_test_obeys_selection

theorem location_selected_missed : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering selectedFirst pair
) :=
CWE.FilterLocationExamples.selected_test_can_limit_filtering

theorem location_broad_selection : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ImproperSpecialElementFiltering allSelected.instances.filtering pair ∧ ¬ LocationLimitedFiltering allSelected pair
) :=
CWE.FilterLocationExamples.broad_selection_does_not_make_a_location_defect

theorem location_complete_all_rules : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ∀ locations input, ¬ LocationLimitedFiltering (atLocations locations stripAll) input
) :=
CWE.FilterLocationExamples.complete_filter_excludes_all_location_rules

theorem location_complete_all_subtypes : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ∀ locations input, ¬ MarkerRelativeFiltering (atLocations locations stripAll) input ∧ ¬ AbsolutePositionFiltering (atLocations locations stripAll) input
) :=
CWE.FilterLocationExamples.complete_filter_excludes_location_subtypes

theorem case_795_to_791 : (
open CWE in ∀ {I W M O E : Type} {f : LocatedFiltering I W M O E} {i : I}, LocationLimitedFiltering f i → IncompleteSpecialElementFiltering f.instances.filtering i
) :=
open CWE in fun h => incompleteInstances_imply_incompleteFiltering (locationLimitedFiltering_implies_incompleteInstances h)

theorem case_791_without_795 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in IncompleteSpecialElementFiltering allSelected.instances.filtering pair ∧ ¬ LocationLimitedFiltering allSelected pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ⟨incompleteInstances_imply_incompleteFiltering unchanged_instances_are_incomplete, broad_selection_does_not_make_a_location_defect.2⟩

theorem case_796_to_795 : (
open CWE in ∀ {I W M O E : Type} {f : LocatedFiltering I W M O E} {i : I}, MarkerRelativeFiltering f i → LocationLimitedFiltering f i
) :=
open CWE in markerRelativeFiltering_implies_locationLimitedFiltering

theorem case_795_without_796 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering (absolute [0]) pair ∧ ¬ MarkerRelativeFiltering (absolute [0]) pair
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ⟨first_position_misses_remaining.1, first_position_is_not_marker_relative⟩

theorem case_797_to_795 : (
open CWE in ∀ {I W M O E : Type} {f : LocatedFiltering I W M O E} {i : I}, AbsolutePositionFiltering f i → LocationLimitedFiltering f i
) :=
open CWE in absolutePositionFiltering_implies_locationLimitedFiltering

theorem case_795_without_797 : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering (relativeToEnd [-1]) separated ∧ ¬ AbsolutePositionFiltering (relativeToEnd [-1]) separated
) :=
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in ⟨end_marker_misses_first.1, end_marker_is_not_absolute⟩

theorem filter_only_last_instance : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in OnlyOneInstanceFiltered (relativeToEnd [-1]).instances separated
) :=
CWE.FilterLocationExamples.only_last_instance_filtered

end VulnologyTests.Proofs.FilterLocations
