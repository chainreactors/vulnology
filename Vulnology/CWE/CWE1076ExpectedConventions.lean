import Vulnology.CWE.SourceConventions

namespace CWE

/-- At least one required convention is violated by the assessed product artifact. -/
def InsufficientAdherenceToConventions {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violates (fun _ => true)

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (InsufficientAdherenceToConventions assessment) := by
  unfold InsufficientAdherenceToConventions
  infer_instance

end CWE
