import VulnologyTests.Assert
import Vulnology.CWE.DotPaths

namespace VulnologyTests.Rejections.DotPaths

-- dot-path-native-grammar-assumed-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in TripleDotTraversal (inputs id dotBody) ".../secret"
) :=
CWE.DotPathExamples.native_triple

-- dot-path-triple-is-quad-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in MultipleDotTraversal legacy ".../secret"
) :=
CWE.DotPathExamples.native_quad

-- dot-path-quad-substring-is-triple-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in TripleDotTraversal legacy "..../secret"
) :=
CWE.DotPathExamples.native_triple

-- dot-path-one-pass-is-final-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in DoubledTripleDotSlashTraversal (inputs (textTransform CWE.TransformationExamples.stripParent) (patternBody ".../...//".toList)) ".../...//secret"
) :=
CWE.DotPathExamples.collapsed_nested

-- dot-path-one-pass-collapse-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter CWE.TransformationExamples.stripParent) ".../...//secret".toList
) :=
CWE.DotPathExamples.nested_filter_collapses

-- dot-path-literal-doubled-escape-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in DoubledDotDotSlashTraversal (inputs id (patternBody "....//".toList)) "....//secret"
) :=
CWE.DotPathExamples.collapsed_doubled

-- dot-path-guarded-escape-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in TripleDotTraversal (guarded legacyConstruct dotBody) ".../secret"
) :=
CWE.DotPathExamples.native_triple

-- dot-path-unchanged-native-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in legacyConstruct ".../secret" = ".../secret"
) :=
by rfl

-- dot-path-wrong-input-overclaim
expect_proof_error
example : (
open CWE CWE.DotPathExamples in TripleDotTraversal legacy ".../other"
) :=
CWE.DotPathExamples.native_triple

end VulnologyTests.Rejections.DotPaths
