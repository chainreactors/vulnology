import Vulnology.CWE.SessionIdentifierReference
import VulnologyExamples.SessionFixationExamples

namespace CWE.SessionFixationExamples

/-- Keep the same existing identifier and session history. Only the independent
resource policy changes between these concrete taxonomy witnesses. -/
theorem resource_scope_changes_verdict :
    SessionFixation vulnerableModel .origin .association .creation .use ∧
    ExternallyControlledReferenceToAnotherSphere (vulnerableModel.reference (vulnerableModel.ownerSphere .creation)) .use ∧
    ¬ ExternallyControlledReferenceToAnotherSphere (vulnerableModel.reference (fun _ _ => True)) .use :=
  ⟨reused_identifier_fixates,
    (SessionIdentifierBinding.authenticated_sphere reused_identifier_fixates).2,
    (SessionIdentifierBinding.broader_sphere reused_identifier_fixates).2⟩

end CWE.SessionFixationExamples
