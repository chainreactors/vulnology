import Vulnology.CWE.CommentInformation

namespace VulnologyTests.Proofs.CommentInformation

theorem case_615_no_sensitive_material_in_comments : (
open CWE in ∀ {R A C I : Type} (m : CommentInformation R A C I) (r : R), (∀ a c i, m.content.SensitiveAt r a i → m.source a → m.commentOf a c → ¬ m.conveys c i) → ¬ InclusionOfSensitiveInformationInSourceCodeComments m r
) :=
@CWE.no_sensitive_comment_excludes_615

end VulnologyTests.Proofs.CommentInformation
