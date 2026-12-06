import VulnologyTests.Assert
import Vulnology.Mod.MatchingSymbols

namespace VulnologyTests.Rejections.MatchingSymbols

-- matching-star-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model domain SyntaxToken.quoted) [7, 42]
) :=
CWE.MatchingSymbolExamples.star_changes

-- matching-question-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model domain SyntaxToken.quoted) [7, 63]
) :=
CWE.MatchingSymbolExamples.question_changes

-- matching-no-results-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [99, 42]
) :=
CWE.MatchingSymbolExamples.star_changes

-- matching-same-results-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model [[42]] SyntaxToken.raw) [42]
) :=
CWE.MatchingSymbolExamples.star_changes

-- matching-permitted-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (permitted) [7, 42]
) :=
CWE.MatchingSymbolExamples.star_changes

-- matching-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.MatchingSymbolExamples in ¬ ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [7, 42]
) :=
CWE.MatchingSymbolExamples.quoted_all_safe CWE.MatchingSymbolExamples.domain [7, 42]

end VulnologyTests.Rejections.MatchingSymbols
