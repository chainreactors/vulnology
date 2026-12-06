import VulnologyTests.Assert
import Vulnology.Mod.FilterLocations

namespace VulnologyTests.Rejections.FilterLocations

-- location-absolute-as-relative-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in MarkerRelativeFiltering (absolute [0]) pair
) :=
CWE.FilterLocationExamples.end_marker_misses_first

-- location-relative-as-absolute-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in AbsolutePositionFiltering (relativeToEnd [-1]) separated
) :=
CWE.FilterLocationExamples.first_position_misses_remaining

-- location-wrong-effect-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering wrongRule pair
) :=
CWE.FilterLocationExamples.first_position_misses_remaining.1

-- location-broad-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering allSelected pair
) :=
CWE.FilterLocationExamples.selected_test_can_limit_filtering

-- location-complete-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.FilteringExamples CWE.FilterLocationExamples in LocationLimitedFiltering (atLocations (.absolute [0]) stripAll) pair
) :=
CWE.FilterLocationExamples.first_position_misses_remaining.1

end VulnologyTests.Rejections.FilterLocations
