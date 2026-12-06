import VulnologyTests.Assert
import Vulnology.Mod.PathRestriction

namespace VulnologyTests.Rejections.PathRestriction

-- path-harmless-traversal-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in PathTraversal paths "sub/../file"
) :=
CWE.PathExamples.parent_lifts_to_path

-- path-unused-use-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in IncorrectlyResolvedReference unconsumed.reference "../secret"
) :=
CWE.PathExamples.used_parent_lifts_to_reference

-- path-internal-external-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in PathTraversal internalName "../secret"
) :=
CWE.PathExamples.parent_lifts_to_path

-- path-wrong-root-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in ¬ PathTraversal wrongRootGuard "../secret"
) :=
CWE.PathExamples.guarded_all_paths_safe CWE.PathExamples.root _

-- path-parent-absolute-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in AbsolutePathTraversal paths "../secret"
) :=
CWE.PathExamples.absolute_escape

-- path-absolute-parent-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in RelativePathTraversal paths "/secret"
) :=
CWE.PathExamples.parent_escape

-- path-raw-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathExamples in ¬ PathTraversal paths "../secret"
) :=
CWE.PathExamples.guarded_all_paths_safe CWE.PathExamples.root _

end VulnologyTests.Rejections.PathRestriction
