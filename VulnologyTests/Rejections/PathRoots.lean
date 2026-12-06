import VulnologyTests.Assert
import Vulnology.CWE.PathRoots

namespace VulnologyTests.Rejections.PathRoots

-- root-slash-as-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in BackslashAbsolutePathTraversal (inputs context) "/secret"
) :=
CWE.RootPathExamples.backslash_escapes

-- root-unc-as-drive-root-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in BackslashAbsolutePathTraversal (inputs context) "\\\\server\\share\\secret"
) :=
CWE.RootPathExamples.backslash_escapes

-- root-incomplete-share-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in UNCSharePathTraversal (inputs context) "\\\\server"
) :=
CWE.RootPathExamples.unc_share_escapes

-- root-parent-as-drive-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal (inputs context) "../secret"
) :=
CWE.RootPathExamples.relative_drive_escapes

-- root-confined-traversal-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal (inputs context) "C:\\sandbox\\secret"
) :=
CWE.RootPathExamples.rooted_drive_escapes

-- root-literal-directive-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in BackslashAbsolutePathTraversal literalInputs "\\secret"
) :=
CWE.RootPathExamples.backslash_escapes

-- root-guarded-drive-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal (guardedInputs context) "C:secret"
) :=
CWE.RootPathExamples.relative_drive_escapes

-- root-components-prove-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ DriveLetterPathTraversal componentOnlyInputs "D:secret"
) :=
by intro wrong; exact (CWE.RootPathExamples.guarded_all_directive_forms_safe CWE.RootPathExamples.context "D:secret").2.2.1 wrong

end VulnologyTests.Rejections.PathRoots
