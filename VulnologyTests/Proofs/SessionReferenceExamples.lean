import VulnologyExamples.SessionReferenceExamples

namespace VulnologyTests.Proofs.SessionReferenceExamples

theorem case_384_same_identifier_under_two_spheres : (
open CWE in open SessionFixationExamples in SessionFixation vulnerableModel .origin .association .creation .use ∧ ExternallyControlledReferenceToAnotherSphere (vulnerableModel.reference (vulnerableModel.ownerSphere .creation)) .use ∧ ¬ ExternallyControlledReferenceToAnotherSphere (vulnerableModel.reference (fun _ _ => True)) .use
) :=
CWE.SessionFixationExamples.resource_scope_changes_verdict

end VulnologyTests.Proofs.SessionReferenceExamples
