import VulnologyTests.Assert
import Vulnology.Mod.WhitespaceSyntax

namespace VulnologyTests.Rejections.WhitespaceSyntax

-- whitespace-space-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.quoted) [7, 32, 8]
) :=
CWE.WhitespaceExamples.space_changes

-- whitespace-tab-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.quoted) [7, 9, 8]
) :=
CWE.WhitespaceExamples.tab_changes

-- whitespace-repeated-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.quoted) [7, 32, 32, 8]
) :=
CWE.WhitespaceExamples.repeated_whitespace_changes

-- whitespace-leading-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.quoted) [32, 7]
) :=
CWE.WhitespaceExamples.leading_whitespace_changes

-- whitespace-trailing-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.quoted) [7, 32]
) :=
CWE.WhitespaceExamples.trailing_whitespace_changes

-- whitespace-permitted-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization permitted [7, 32, 8]
) :=
CWE.WhitespaceExamples.space_changes

-- whitespace-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization missingObservation [7, 32, 8]
) :=
CWE.WhitespaceExamples.space_changes

-- whitespace-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.WhitespaceExamples in ¬ ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32, 8]
) :=
CWE.WhitespaceExamples.quoted_all_safe [7, 32, 8]

end VulnologyTests.Rejections.WhitespaceSyntax
