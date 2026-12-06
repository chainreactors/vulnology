import Vulnology.CWE.SessionCredentialModel

namespace VulnologyTests.Proofs.SessionCredentialModel

theorem case_1466_to_1464_refinement : (
open CWE in ∀ {Occurrence Session Identity Evidence Actor Moment Credential : Type} {m : SessionCredentialInvalidation Occurrence Session Identity Evidence Actor Moment Credential}
    {creation trigger session}
    (defect : ImproperSessionInvalidationAfterCredentialChange m creation trigger session),
  ImproperSessionInvalidation m.invalidation creation trigger session
) :=
@CWE.credentialChangeInvalidation_implies_improperInvalidation

end VulnologyTests.Proofs.SessionCredentialModel
