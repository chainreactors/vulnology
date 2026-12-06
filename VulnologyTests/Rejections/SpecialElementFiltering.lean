import VulnologyTests.Assert
import Vulnology.Mod.SpecialElementFiltering

namespace VulnologyTests.Rejections.SpecialElementFiltering

-- filter-two-as-one-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in OnlyOneInstanceFiltered (instances stripTwo) triple
) :=
CWE.FilteringExamples.exactly_one_filtered

-- filter-missing-incomplete-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteSpecialElementFiltering absentFilter pair
) :=
CWE.FilteringExamples.source_filtering_incomplete

-- filter-unsent-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering unsent pair
) :=
CWE.FilteringExamples.filtering_is_improper

-- filter-unchanged-partial-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in PartialMultipleInstanceFiltering (instances id) pair
) :=
CWE.FilteringExamples.some_instances_filtered

-- filter-new-as-original-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances recreate) pair
) :=
CWE.FilteringExamples.original_instance_survives

-- filter-one-available-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering (filtering stripOne) [.separator]
) :=
CWE.FilteringExamples.filtering_is_improper

-- filter-complete-improper-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in ImproperSpecialElementFiltering (filtering stripAll) pair
) :=
CWE.FilteringExamples.filtering_is_improper

-- filter-complete-instance-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples in IncompleteInstanceFiltering (instances stripAll) pair
) :=
CWE.FilteringExamples.original_instance_survives

end VulnologyTests.Rejections.SpecialElementFiltering
