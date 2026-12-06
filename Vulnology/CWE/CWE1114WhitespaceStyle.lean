import Vulnology.CWE.CWE1078SourceCodeStyle

namespace CWE

def InappropriateWhitespaceStyle {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violatesStyle Conventions.Facet.isWhitespace

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (InappropriateWhitespaceStyle assessment) := by
  unfold InappropriateWhitespaceStyle
  infer_instance

end CWE
