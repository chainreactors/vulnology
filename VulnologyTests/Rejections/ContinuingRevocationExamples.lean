import VulnologyTests.Assert
import VulnologyExamples.ContinuingRevocationExamples

namespace VulnologyTests.Rejections.ContinuingRevocationExamples

-- continuing-revocation-cache-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ MissingPostInitialRevocationCheck (model cached scenario) .initial .action
) :=
open CWE.ContinuingRevocationExamples in repaired_excludes_missing scenario

-- continuing-revocation-cache-execution-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ PostInitialRevocationExecution (model cached scenario) .initial .revoked .action
) :=
open CWE.ContinuingRevocationExamples in repaired_excludes_execution scenario

-- continuing-revocation-refresh-without-correctness-overclaim
expect_proof_error
example : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ PostInitialRevocationExecution (model (fun request => fromCurrentView request true) scenario) .initial .revoked .action
) :=
open CWE.ContinuingRevocationExamples in correct_refreshed_view_excludes_execution scenario true (by decide)

end VulnologyTests.Rejections.ContinuingRevocationExamples
