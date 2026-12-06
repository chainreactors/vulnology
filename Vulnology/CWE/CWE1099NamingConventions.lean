import Vulnology.Mod.SourceConventions
import Vulnology.CWE.NamingConventions

namespace CWE

/-- The approved convention selects which identifiers are comparable. A
finding can occur in code, documentation or another product artifact. -/
def InconsistentNamingConventions {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violates (fun facet => facet == .naming)

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (InconsistentNamingConventions assessment) := by
  unfold InconsistentNamingConventions
  infer_instance

end CWE
