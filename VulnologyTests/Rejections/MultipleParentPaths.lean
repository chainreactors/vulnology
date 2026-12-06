import VulnologyTests.Assert
import Vulnology.CWE.MultipleParentPaths

namespace VulnologyTests.Rejections.MultipleParentPaths

-- multiple-parent-slash-as-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalBackslashTraversal (inputs true) "dir/../../secret"
) :=
CWE.MultipleParentExamples.backslash_multiple_escape

-- multiple-parent-unsupported-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalBackslashTraversal (inputs false) "dir\\..\\..\\secret"
) :=
CWE.MultipleParentExamples.backslash_multiple_escape

-- multiple-parent-only-one-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ¬ MultipleInternalSlashTraversal (erased false .slash) "dir/../../../secret"
) :=
(CWE.MultipleParentExamples.erased_guarded_all_forms_safe false .slash "dir/../../../secret").1

-- multiple-parent-guarded-escape-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalSlashTraversal (erasedGuarded false .slash) "dir/../../../secret"
) :=
CWE.MultipleParentExamples.one_removal_misses_slash

-- multiple-parent-removed-survives-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ErasedBefore (parentStep .slash) ((run .slash 3).occurrence 0) ((run .slash 2).occurrence 0)
) :=
CWE.MultipleParentExamples.erase_slash_preserves_later_occurrence

-- multiple-parent-one-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in 2 ≤ (run .slash 1).count
) :=
by decide

-- multiple-parent-invalid-position-render-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ((run .slash 2).occurrence 2).render = (run .slash 2).render
) :=
by rfl

-- multiple-parent-constructed-is-original-overclaim
expect_proof_error
example : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in eraseOne .slash "dir/../../../secret" = "dir/../../../secret"
) :=
by rfl

end VulnologyTests.Rejections.MultipleParentPaths
