import VulnologyTests.Assert
import Vulnology.Mod.PathEquivalence

namespace VulnologyTests.Rejections.PathEquivalence

-- path-equivalence-nonreading-disclosed-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure nonreading "protected/./secret"
) :=
CWE.PathEquivalenceExamples.single_dot_alias

-- path-equivalence-public-disclosed-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure vulnerable "public/./file"
) :=
CWE.PathEquivalenceExamples.single_dot_alias

-- path-equivalence-directory-traversal-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathTraversal CWE.PathExamples.paths "protected/./secret"
) :=
CWE.PathExamples.parent_escape

-- path-equivalence-canonical-name-bypass-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure vulnerable protectedName
) :=
CWE.PathEquivalenceExamples.single_dot_alias

-- path-equivalence-guarded-disclosed-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure guarded "protected/./secret"
) :=
CWE.PathEquivalenceExamples.single_dot_alias

-- path-equivalence-different-object-alias-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in resolve protectedName = resolve "public/file"
) :=
by rfl

end VulnologyTests.Rejections.PathEquivalence
