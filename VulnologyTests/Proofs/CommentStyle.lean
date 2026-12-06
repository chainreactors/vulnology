import Vulnology.Mod.CommentStyle

namespace VulnologyTests.Proofs.CommentStyle

theorem case_1113_to_1078_style_rule : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E), InappropriateCommentStyle a → InappropriateSourceCodeStyle a
) :=
fun _ violation => CWE.Conventions.Assessment.styleViolation_implies_sourceStyle violation

end VulnologyTests.Proofs.CommentStyle
