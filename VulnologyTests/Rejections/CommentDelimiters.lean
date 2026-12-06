import VulnologyTests.Assert
import Vulnology.Mod.CommentDelimiters

namespace VulnologyTests.Rejections.CommentDelimiters

-- comment-line-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) [7, 35, 8, 9]
) :=
CWE.CommentDelimiterExamples.line_comment_changes

-- comment-block-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) [7, 47, 42, 8, 42, 47, 9]
) :=
CWE.CommentDelimiterExamples.block_comment_changes

-- comment-unclosed-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) [7, 47, 42, 8]
) :=
CWE.CommentDelimiterExamples.unclosed_comment_changes

-- comment-empty-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) [47, 42, 42, 47]
) :=
CWE.CommentDelimiterExamples.empty_comment_changes

-- comment-permitted-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization permitted [7, 35, 8, 9]
) :=
CWE.CommentDelimiterExamples.line_comment_changes

-- comment-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization missingObservation [7, 35, 8, 9]
) :=
CWE.CommentDelimiterExamples.line_comment_changes

-- comment-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CommentDelimiterExamples in ¬ ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 35, 8, 9]
) :=
CWE.CommentDelimiterExamples.quoted_all_safe [7, 35, 8, 9]

end VulnologyTests.Rejections.CommentDelimiters
