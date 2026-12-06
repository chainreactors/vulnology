import VulnologyTests.Assert
import VulnologyExamples.PathCharacterOrderExamples

namespace VulnologyTests.Rejections.PathCharacterOrderExamples

-- character-order-rechecked-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterOrderExamples in ValidateBeforeFilter dotFilter rechecked "protected/se.cret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_can_invalidate_precheck

-- character-order-public-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterOrderExamples in ValidateBeforeFilter dotFilter precheck "public/report.txt".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_can_invalidate_precheck

-- character-order-already-invalid-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterOrderExamples in ValidateBeforeFilter dotFilter precheck "protected/secret".toList
) :=
CWE.PathCharacterOrderExamples.internal_dot_can_invalidate_precheck

end VulnologyTests.Rejections.PathCharacterOrderExamples
