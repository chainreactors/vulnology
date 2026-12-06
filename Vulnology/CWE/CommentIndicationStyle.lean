import Vulnology.CWE.CommentIndication
import Vulnology.Mod.SourceConventions

namespace CWE.CommentIndication

def convention (Site : Type) := Conventions.reportedRule "reported-source-comment-issues" .comments (@sites Site)

theorem to_style (a : Conventions.Assessment (Assessment Site) Site Empty)
    (source : a.kind = .sourceCode) (approved : convention Site ∈ a.approved)
    (bad : SuspiciousComment a.artifact) : InappropriateSourceCodeStyle a :=
  ⟨source,_,approved,rfl,(Conventions.reportedRule_violated_iff ..).mpr ((sites_iff _).mpr bad)⟩

theorem without_style_rule : ∃ a : Conventions.Assessment (Assessment Nat) Nat Empty,
    SuspiciousComment a.artifact ∧ ¬ InappropriateSourceCodeStyle a := by
  refine ⟨⟨⟨[(0,some .incompleteFunctionality)]⟩,.sourceCode,[]⟩,readings.1 _,?_⟩
  rintro ⟨_,_,absent,_⟩
  cases absent

end CWE.CommentIndication
