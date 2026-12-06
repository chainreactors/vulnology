import VulnologyExamples.CommentedOutCodeExamples

namespace VulnologyTests.Proofs.CommentedOutCodeExamples

theorem case_1085_strictly_above_approved_maximum : (
CWE.InvokableWithExcessiveCommentedOutCode CWE.CommentedOutCode.Examples.approved CWE.CommentedOutCode.Examples.excessive
) :=
by decide

theorem case_1085_duplicate_evidence_is_at_limit : (
¬ CWE.InvokableWithExcessiveCommentedOutCode CWE.CommentedOutCode.Examples.approved CWE.CommentedOutCode.Examples.equal
) :=
by decide

theorem case_1085_other_scope_is_not_evidence : (
¬ CWE.InvokableWithExcessiveCommentedOutCode CWE.CommentedOutCode.Examples.approved CWE.CommentedOutCode.Examples.other
) :=
by decide

end VulnologyTests.Proofs.CommentedOutCodeExamples
