import Vulnology.CWE.CommentContentSource

namespace VulnologyTests.Proofs.CommentContentSource

theorem case_615_reviewed_comment_range_equivalence : (
open CWE.CommentContent in ∀ e : Evidence, e.test = true ↔ e.meaning
) :=
CWE.CommentContent.Evidence.correct

end VulnologyTests.Proofs.CommentContentSource
