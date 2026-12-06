import VulnologyTests.Assert
import Vulnology.CWE.UnixSymbolicLink

namespace VulnologyTests.Rejections.UnixSymbolicLink

-- 61-non-open-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in
UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => False) "symbolic"
) :=
CWE.UnixSymbolicLink.symbolic_open

-- 61-hard-link-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in
UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => True) "hard"
) :=
CWE.UnixSymbolicLink.symbolic_open

end VulnologyTests.Rejections.UnixSymbolicLink
