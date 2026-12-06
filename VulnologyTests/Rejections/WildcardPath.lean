import VulnologyTests.Assert
import Vulnology.CWE.WildcardPath

namespace VulnologyTests.Rejections.WildcardPath

-- wildcard-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.WildcardExamples in WildcardPathInput (guarded true) "records*"
) :=
CWE.WildcardExamples.wildcard_reaches_protected

-- wildcard-literal-overclaim
expect_proof_error
example : (
open CWE CWE.WildcardExamples in WildcardPathInput (input false spellingGate) "records*"
) :=
CWE.WildcardExamples.wildcard_reaches_protected

-- wildcard-public-overclaim
expect_proof_error
example : (
open CWE CWE.WildcardExamples in WildcardPathInput vulnerable "public*"
) :=
CWE.WildcardExamples.wildcard_reaches_protected

-- wildcard-single-result-overclaim
expect_proof_error
example : (
CWE.WildcardExamples.expand true "records*" = [1]
) :=
by rfl

-- wildcard-first-only-all-safe-overclaim
expect_proof_error
example : (
open CWE CWE.WildcardExamples in allIntended (expand true "records*")
) :=
CWE.WildcardExamples.select_returns_all_intended CWE.WildcardExamples.public_expansion_allowed

-- wildcard-empty-overclaim
expect_proof_error
example : (
open CWE CWE.WildcardExamples in WildcardPathInput vulnerable "missing*"
) :=
CWE.WildcardExamples.wildcard_reaches_protected

end VulnologyTests.Rejections.WildcardPath
