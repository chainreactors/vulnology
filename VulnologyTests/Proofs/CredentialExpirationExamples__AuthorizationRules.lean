import VulnologyExamples.CredentialExpirationExamples
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.CredentialExpirationExamples__AuthorizationRules

theorem case_1469_denial_without_inspection_preserves_the_protected_value : (
open CWE CWE.CredentialExpirationExamples CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation in
  let result := evaluate .denyAll (environment .token) counter request
  let access : AccessControl Unit := ⟨fun _ => True, fun _ => ¬ (known .token).context.Expired,
    fun _ => denied.decision = .ok true, fun _ => result.1.protectedValue > counter.protectedValue⟩
  result = (counter, .completed (known .token) denied) ∧ ImproperCheckForCredentialExpiration (model (known .token) denied) () ∧
    ¬ ImproperAccessControl access ()
) :=
open CWE CWE.CredentialExpirationExamples in by
  obtain ⟨actual, missing⟩ := denying_without_inspection_is_not_repair
  refine ⟨actual, missing, ?_⟩
  rintro (spec | enforcement)
  · cases spec.2.2
  · exact Nat.lt_irrefl 3 enforcement.2.2.2

end VulnologyTests.Proofs.CredentialExpirationExamples__AuthorizationRules
