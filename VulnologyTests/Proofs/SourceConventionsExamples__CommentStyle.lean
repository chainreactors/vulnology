import VulnologyExamples.SourceConventionsExamples
import Vulnology.Mod.CommentStyle

namespace VulnologyTests.Proofs.SourceConventionsExamples__CommentStyle

theorem case_1078_formatting_without_comment_rule : (
open CWE CWE.Conventions.Examples in InappropriateSourceCodeStyle formattingOnly ∧ ¬ InappropriateCommentStyle formattingOnly
) :=
by decide

end VulnologyTests.Proofs.SourceConventionsExamples__CommentStyle
