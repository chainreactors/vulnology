import VulnologyTests.Assert
import Vulnology.CWE.DirectoryParentPaths

namespace VulnologyTests.Rejections.DirectoryParentPaths

-- directory-parent-slash-as-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in DirectoryParentBackslashTraversal (inputs true) "sub/dir/../../../secret"
) :=
CWE.DirectoryParentExamples.backslash_directory_escape

-- directory-parent-backslash-as-slash-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in DirectoryParentSlashTraversal (inputs true) "sub\\dir\\..\\..\\..\\secret"
) :=
CWE.DirectoryParentExamples.slash_directory_escape

-- directory-parent-unsupported-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in DirectoryParentBackslashTraversal (inputs false) "sub\\dir\\..\\..\\..\\secret"
) :=
CWE.DirectoryParentExamples.backslash_directory_escape

-- directory-parent-guarded-escape-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in DirectoryParentSlashTraversal (guarded false) "sub/dir/../../../secret"
) :=
CWE.DirectoryParentExamples.slash_directory_escape

-- directory-parent-windows-literal-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in (inputs true).approvedName "request" .slash "dir\\name".toList
) :=
CWE.DirectoryParentExamples.unix_backslash_can_be_directory_data

-- directory-parent-start-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.DirectoryParentExamples in ¬ DirectoryParentSlashTraversal (startOnly false) "sub/dir/../../../secret"
) :=
(CWE.DirectoryParentExamples.safe_parent_excludes_directory_forms false "sub/dir/../../../secret").1

end VulnologyTests.Rejections.DirectoryParentPaths
