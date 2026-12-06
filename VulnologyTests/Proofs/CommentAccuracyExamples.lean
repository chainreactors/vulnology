import VulnologyExamples.CommentAccuracyExamples

namespace VulnologyTests.Proofs.CommentAccuracyExamples

theorem case_1116_contradiction_requires_same_portion_and_aspect : (
CWE.InaccurateSourceCodeComment [CWE.SourceCommentAccuracy.Examples.claim] CWE.SourceCommentAccuracy.Examples.observed
) :=
by decide

theorem case_1116_unknown_is_not_contradiction : (
CWE.SourceCommentAccuracy.Examples.claim.compare CWE.SourceCommentAccuracy.Examples.unknown = .unknown
) :=
rfl

theorem case_1116_foreign_portion_is_not_contradiction : (
¬ CWE.InaccurateSourceCodeComment [CWE.SourceCommentAccuracy.Examples.claim] CWE.SourceCommentAccuracy.Examples.other
) :=
by decide

theorem case_1116_absent_comment_is_not_contradiction : (
¬ CWE.InaccurateSourceCodeComment ([] : List (ClaimObservation.Claim String Bool String Nat)) CWE.SourceCommentAccuracy.Examples.observed
) :=
by decide

end VulnologyTests.Proofs.CommentAccuracyExamples
