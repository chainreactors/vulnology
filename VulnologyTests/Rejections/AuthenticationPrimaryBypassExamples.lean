import VulnologyTests.Assert
import VulnologyExamples.AuthenticationPrimaryBypassExamples

namespace VulnologyTests.Rejections.AuthenticationPrimaryBypassExamples

-- primary-bypass-unsafe-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented overflow) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.repaired_excludes_primary_bypass CWE.AuthenticationPrimaryBypassExamples.overflow

-- primary-bypass-anonymous-spoofing-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in AuthenticationSpoofing (mechanism implemented overflow).execution ((), anonymous)
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_primary_bypass

-- primary-bypass-single-input-soundness-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in AuthenticationBypassByPrimaryWeakness { mechanism implemented overflow with algorithm := weakAlgorithm } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_primary_bypass

end VulnologyTests.Rejections.AuthenticationPrimaryBypassExamples
