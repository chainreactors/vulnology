import VulnologyTests.Assert
import Vulnology.CWE.PathSpelling

namespace VulnologyTests.Rejections.PathSpelling

-- spelling-trailing-slash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in TrailingSlashPathInput (guarded false) "protected/secret/"
) :=
CWE.PathSpellingExamples.trailing_slash_bypass

-- spelling-multiple-leading-slash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleLeadingSlashPathInput (guarded false) "//sandbox/protected/secret"
) :=
CWE.PathSpellingExamples.leading_slashes_bypass

-- spelling-multiple-internal-slash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleInternalSlashPathInput (guarded false) "protected//secret"
) :=
CWE.PathSpellingExamples.internal_slashes_bypass

-- spelling-multiple-trailing-slash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleTrailingSlashPathInput (guarded false) "protected/secret//"
) :=
CWE.PathSpellingExamples.trailing_slashes_bypass

-- spelling-multiple-internal-backslash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleInternalBackslashPathInput (guarded true) "protected\\\\secret"
) :=
CWE.PathSpellingExamples.internal_backslashes_bypass

-- spelling-trailing-backslash-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in TrailingBackslashPathInput (guarded true) "protected\\secret\\"
) :=
CWE.PathSpellingExamples.trailing_backslash_bypass

-- spelling-single-dot-directory-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in SingleDotDirectoryPathInput (guarded false) "protected/./secret"
) :=
CWE.PathSpellingExamples.dot_directory_bypass

-- spelling-unsupported-backslash-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleInternalBackslashPathInput (vulnerable false) "protected\\\\secret"
) :=
CWE.PathSpellingExamples.internal_backslashes_bypass

-- spelling-wrong-source-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in trailingSlash.render = "protected/other/"
) :=
by rfl

-- spelling-single-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PathSpellingExamples in MultipleLeadingSlashPathInput (vulnerable false) "/sandbox/protected/secret"
) :=
CWE.PathSpellingExamples.leading_slashes_bypass

end VulnologyTests.Rejections.PathSpelling
