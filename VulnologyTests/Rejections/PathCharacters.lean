import VulnologyTests.Assert
import Vulnology.CWE.PathCharacters

namespace VulnologyTests.Rejections.PathCharacters

-- character-trailing-dot-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in TrailingDotPathInput (guarded .trailingDot) "protected/secret."
) :=
CWE.PathCharacterExamples.trailing_dot_bypass

-- character-multiple-trailing-dot-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in MultipleTrailingDotPathInput (guarded .trailingDot) "protected/secret...."
) :=
CWE.PathCharacterExamples.trailing_dots_bypass

-- character-internal-dot-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (guarded .internalDot) "protected/se.cret"
) :=
CWE.PathCharacterExamples.internal_dot_bypass

-- character-multiple-internal-dot-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in MultipleInternalDotPathInput (guarded .internalDot) "protected/se...cret"
) :=
CWE.PathCharacterExamples.internal_dots_bypass

-- character-trailing-space-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in TrailingSpacePathInput (guarded .trailingSpace) "protected/secret "
) :=
CWE.PathCharacterExamples.trailing_space_bypass

-- character-leading-space-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in LeadingSpacePathInput (guarded .leadingSpace) " protected/secret"
) :=
CWE.PathCharacterExamples.leading_space_bypass

-- character-internal-space-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in InternalSpacePathInput (guarded .internalSpace) "protected/se cret"
) :=
CWE.PathCharacterExamples.internal_space_bypass

-- character-literal-dot-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (vulnerable .literal) "protected/se.cret"
) :=
CWE.PathCharacterExamples.internal_dot_bypass

-- character-literal-space-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in InternalSpacePathInput (vulnerable .literal) "protected/se cret"
) :=
CWE.PathCharacterExamples.internal_space_bypass

-- character-other-change-overclaim
expect_proof_error
example : (
open CWE.PathCharacterExamples in constructed .internalSpace "protected/se.cret " = "protected/secret"
) :=
by rfl

-- character-one-internal-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in MultipleInternalDotPathInput (vulnerable .internalDot) "protected/se.cret"
) :=
CWE.PathCharacterExamples.internal_dots_bypass

-- character-one-trailing-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in MultipleTrailingDotPathInput (vulnerable .trailingDot) "protected/secret."
) :=
CWE.PathCharacterExamples.trailing_dots_bypass

-- character-nbsp-overclaim
expect_proof_error
example : (
open CWE CWE.PathCharacterExamples in InternalSpacePathInput (vulnerable .internalSpace) "protected/se cret"
) :=
CWE.PathCharacterExamples.internal_space_bypass

end VulnologyTests.Rejections.PathCharacters
