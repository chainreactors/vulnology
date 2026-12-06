import VulnologyExamples.HttpMethodAssuranceExamples

namespace VulnologyTests.Proofs.HttpMethodAssuranceExamples

theorem case_650_read_only_handler : (
open CWE CWE.HTTPMethod in TrustingHTTPPermissionMethods Examples.verbPolicy ∧ ∀ conforms, ¬ InterpretationConflict (Examples.read.interaction Examples.verbPolicy conforms) ()
) :=
CWE.HTTPMethod.Examples.read_only_route

theorem case_650_reviewed_GET : (
open CWE CWE.HTTPMethod in Examples.reviewedPolicy.certifiesReadOnly () "GET" .handler ∧ ¬ TrustingHTTPPermissionMethods Examples.reviewedPolicy
) :=
CWE.HTTPMethod.Examples.reviewed_get

theorem case_650_other_verbs_restricted : (
open CWE CWE.HTTPMethod in (∀ method, method ≠ "GET" → ¬ Examples.verbPolicy.certifiesReadOnly () method .verb) ∧ TrustingHTTPPermissionMethods Examples.verbPolicy
) :=
CWE.HTTPMethod.Examples.blocked_other_methods

end VulnologyTests.Proofs.HttpMethodAssuranceExamples
