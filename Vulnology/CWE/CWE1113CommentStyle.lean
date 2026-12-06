import Vulnology.Mod.SourceConventions
import Vulnology.CWE.CommentInventory
import Vulnology.CWE.CommentStyle

namespace CWE

def InappropriateCommentStyle {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violatesStyle (fun facet => facet == .comments)

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (InappropriateCommentStyle assessment) := by
  unfold InappropriateCommentStyle
  infer_instance

end CWE
