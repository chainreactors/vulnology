import Vulnology.CWE.CommentPublication

namespace VulnologyTests.Proofs.CommentPublication

theorem case_615_same_source_provided_without_intent : (
open CWE in ∀ {R A I Actor C : Type} (m : SourceInformation R A I Actor) (member : A → C → Prop) (conveys : C → I → Prop) (r : R), (∀ a c i, m.files.content.SensitiveAt r a i → member a c → conveys c i → ∃ actor, m.intendedSourceAccess actor a = some false ∧ m.providesSource r a actor) → InclusionOfSensitiveInformationInSourceCodeComments (m.comments member conveys) r → SensitiveInformationInSource m r
) :=
@CWE.source_comment_with_unintended_access

theorem case_615_unpublished_sensitive_comment : (
open CWE in ∃ m : SourceInformation Unit Unit Unit Unit, InclusionOfSensitiveInformationInSourceCodeComments (m.comments (fun _ (_ : Unit) => True) (fun _ _ => True)) () ∧ ¬ SensitiveInformationInSource m ()
) :=
CWE.unpublished_comment_boundary

end VulnologyTests.Proofs.CommentPublication
