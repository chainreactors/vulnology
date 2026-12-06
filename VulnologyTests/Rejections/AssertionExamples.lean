import VulnologyTests.Assert
import VulnologyExamples.AssertionExamples

namespace VulnologyTests.Rejections.AssertionExamples

-- assertion-abort-policy-waiver-overclaim
expect_proof_error
example : (
open CWE CWE.AssertionProtocol CWE.AssertionExamples in ¬ReachableAssertion (model step (environment permissive) unsafeAbort physical 617) ()
) :=
open CWE CWE.AssertionProtocol CWE.AssertionExamples in isolated_assertion_is_not_617

-- assertion-isolated-excessive-overclaim
expect_proof_error
example : (
open CWE CWE.AssertionProtocol CWE.AssertionExamples in ReachableAssertion (model step environment isolated physical 617) ()
) :=
open CWE CWE.AssertionProtocol CWE.AssertionExamples in collateral_disconnect_is_617

-- assertion-repaired-assertion-overclaim
expect_proof_error
example : (
open CWE CWE.AssertionProtocol CWE.AssertionExamples in ReachableAssertion (model step environment repaired physical 617) ()
) :=
open CWE CWE.AssertionProtocol CWE.AssertionExamples in abort_for_any_necessity_contract ownOnly

end VulnologyTests.Rejections.AssertionExamples
