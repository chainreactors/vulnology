import VulnologyTests.Assert
import Vulnology.Mod.SpecialElementConsistency

namespace VulnologyTests.Rejections.SpecialElementConsistency

-- consistency-wrong-order-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.quoted) [1, 7, 0]
) :=
CWE.SpecialElementConsistencyExamples.wrong_order

-- consistency-wrong-nesting-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.quoted) [0, 2, 1, 3]
) :=
CWE.SpecialElementConsistencyExamples.wrong_nesting

-- consistency-reserved-words-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.quoted) [12, 13, 7, 10, 11]
) :=
CWE.SpecialElementConsistencyExamples.wrong_reserved_word_order

-- consistency-not-required-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling notRequired [1, 7, 0]
) :=
CWE.SpecialElementConsistencyExamples.wrong_order

-- consistency-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling missingObservation [1, 7, 0]
) :=
CWE.SpecialElementConsistencyExamples.wrong_order

-- consistency-single-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [1]
) :=
CWE.SpecialElementConsistencyExamples.wrong_order

-- consistency-balanced-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 7, 3, 1]
) :=
CWE.SpecialElementConsistencyExamples.wrong_nesting

-- consistency-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SpecialElementConsistencyExamples in ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 1, 3]
) :=
CWE.SpecialElementConsistencyExamples.quoted_all_safe [0, 2, 1, 3]

end VulnologyTests.Rejections.SpecialElementConsistency
