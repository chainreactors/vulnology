import VulnologyTests.Assert
import Vulnology.CWE.ParentPaths

namespace VulnologyTests.Rejections.ParentPaths

-- parent-wrong-original-slash-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotBackslashTraversal (inputs true) "../secret"
) :=
CWE.ParentPathExamples.backslash_parent_escape

-- parent-wrong-original-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotSlashTraversal (inputs true) "..\\secret"
) :=
CWE.ParentPathExamples.slash_spelling_remains_supported_on_windows

-- parent-literal-backslash-as-navigation-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotBackslashTraversal (inputs false) "..\\secret"
) :=
CWE.ParentPathExamples.backslash_parent_escape

-- parent-start-only-proves-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in ¬ SlashDotDotSlashTraversal (startOnly false) "sub/../../secret"
) :=
(CWE.ParentPathExamples.guarded_all_forms_safe false "sub/../../secret").2.1

-- parent-guarded-slash-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotSlashTraversal (guarded false) "../secret"
) :=
CWE.ParentPathExamples.slash_parent_escape

-- parent-guarded-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotBackslashTraversal (guarded true) "..\\secret"
) :=
CWE.ParentPathExamples.backslash_parent_escape

-- parent-confined-is-escape-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in DotDotSlashTraversal (inputs false) "sub/../file"
) :=
CWE.ParentPathExamples.slash_parent_escape

-- parent-pre-prepare-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathExamples in ∀ returned, preCanonicalSelect true CWE.PathExamples.root "..\\secret" = some returned → CWE.PathExamples.beneath CWE.PathExamples.root returned
) :=
by intro returned delivered; exact CWE.ParentPathExamples.select_returns_confined delivered

end VulnologyTests.Rejections.ParentPaths
