import Vulnology.CWE.CommentIndicationStyle

namespace VulnologyTests.Proofs.CommentIndicationStyle

theorem case_546_approved_style : (
open CWE CWE.CommentIndication in ∀ {Site : Type} (a : Conventions.Assessment (Assessment Site) Site Empty), a.kind = .sourceCode → convention Site ∈ a.approved → SuspiciousComment a.artifact → InappropriateSourceCodeStyle a
) :=
@CWE.CommentIndication.to_style

theorem case_546_without_style_rule : (
open CWE CWE.CommentIndication in ∃ a : Conventions.Assessment (Assessment Nat) Nat Empty, SuspiciousComment a.artifact ∧ ¬ InappropriateSourceCodeStyle a
) :=
CWE.CommentIndication.without_style_rule

end VulnologyTests.Proofs.CommentIndicationStyle
