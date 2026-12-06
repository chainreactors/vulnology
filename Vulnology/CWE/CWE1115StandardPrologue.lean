import Vulnology.CWE.CWE1114WhitespaceStyle

namespace CWE

def SourceElementMissingStandardPrologue {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violatesStyle (fun facet => facet == .prologue)

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (SourceElementMissingStandardPrologue assessment) := by
  unfold SourceElementMissingStandardPrologue
  infer_instance

end CWE
