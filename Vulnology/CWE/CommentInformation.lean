import Vulnology.CWE.InformationExposure

namespace CWE

/-- Lexical comment membership, the information conveyed by a comment, and its
independent sensitivity classification are all for the same product artifact. -/
structure CommentInformation (Run Artifact Comment Information : Type) where
  content : InformationContent Run Artifact Information
  source : Artifact → Prop
  commentOf : Artifact → Comment → Prop
  conveys : Comment → Information → Prop

def InclusionOfSensitiveInformationInSourceCodeComments (m : CommentInformation R A C I) (r : R) : Prop :=
  ∃ a c i, m.content.SensitiveAt r a i ∧ m.source a ∧ m.commentOf a c ∧ m.conveys c i

theorem no_sensitive_comment_excludes_615 (m : CommentInformation R A C I) (r : R)
    (review : ∀ a c i, m.content.SensitiveAt r a i → m.source a → m.commentOf a c → ¬ m.conveys c i) :
    ¬ InclusionOfSensitiveInformationInSourceCodeComments m r := by
  rintro ⟨a, c, i, sensitive, source, member, says⟩
  exact review a c i sensitive source member says

end CWE
