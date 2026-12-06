import Vulnology.Mod.CommentDelimiters

namespace VulnologyTests.Proofs.CommentDelimiters

theorem comment_line : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 35, 8, 9]
) :=
CWE.CommentDelimiterExamples.line_comment_changes

theorem comment_block : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 47, 42, 8, 42, 47, 9]
) :=
CWE.CommentDelimiterExamples.block_comment_changes

theorem comment_unclosed : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [7, 47, 42, 8]
) :=
CWE.CommentDelimiterExamples.unclosed_comment_changes

theorem comment_empty : (
open CWE CWE.CommentDelimiterExamples in ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [47, 42, 42, 47]
) :=
CWE.CommentDelimiterExamples.empty_comment_changes

theorem comment_keeps_suffix : (
open CWE CWE.CommentDelimiterExamples in (parse (SyntaxToken.raw [7, 47, 42, 8, 42, 47, 9])).outcome = some [7, 9]
) :=
CWE.CommentDelimiterExamples.block_keeps_following_data

theorem comment_unclosed_rejects : (
open CWE CWE.CommentDelimiterExamples in (parse (SyntaxToken.raw [7, 47, 42, 8])).outcome = none
) :=
CWE.CommentDelimiterExamples.unclosed_rejects

theorem comment_quoted_all : (
open CWE CWE.CommentDelimiterExamples in ∀ input, ¬ ImproperCommentDelimiterNeutralization (model SyntaxToken.quoted) input
) :=
CWE.CommentDelimiterExamples.quoted_all_safe

theorem comment_ordinary_slash : (
open CWE CWE.CommentDelimiterExamples in ¬ ImproperCommentDelimiterNeutralization (model SyntaxToken.raw) [47, 7]
) :=
CWE.CommentDelimiterExamples.ordinary_slash_not_comment

theorem comment_wrong_body : (
open CWE CWE.CommentDelimiterExamples in (⟨⟨[35], 1⟩, .suppressed [9]⟩ : SyntaxUse Nat (CommentEffect Nat)) ∉ (observe (SyntaxToken.raw [7, 35, 8, 9])).uses
) :=
CWE.CommentDelimiterExamples.wrong_suppressed_body_not_observed

theorem comment_permitted : (
open CWE CWE.CommentDelimiterExamples in ∀ input, ¬ ImproperCommentDelimiterNeutralization permitted input
) :=
CWE.CommentDelimiterExamples.permitted_comments_not_a_failure

theorem comment_no_observation : (
open CWE CWE.CommentDelimiterExamples in ∀ input, ¬ ImproperCommentDelimiterNeutralization missingObservation input
) :=
CWE.CommentDelimiterExamples.missing_observation_safe

theorem comment_lifts_138 : (
open CWE CWE.CommentDelimiterExamples in ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [7, 35, 8, 9]
) :=
CWE.commentDelimiterNeutralization_implies_improperSpecialElementNeutralization CWE.CommentDelimiterExamples.line_comment_changes

theorem case_151_to_138 : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : CommentDelimiters Input Wire Meaning Token} {input : Input}, ImproperCommentDelimiterNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.commentDelimiterNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_151 : (
open CWE CWE.CommentDelimiterExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 35, 8, 9] ∧ ¬ ImproperCommentDelimiterNeutralization permitted [7, 35, 8, 9]
) :=
by
  have changed := CWE.commentDelimiterNeutralization_implies_improperSpecialElementNeutralization CWE.CommentDelimiterExamples.line_comment_changes
  exact ⟨changed, CWE.CommentDelimiterExamples.permitted_comments_not_a_failure _⟩

end VulnologyTests.Proofs.CommentDelimiters
