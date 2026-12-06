import VulnologyExamples.CredentialLifetimeExamples
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.CredentialLifetimeExamples__AuthorizationRules

theorem case_1472_independently_revoked_access_closes_before_the_approved_expiry : (
open CWE CWE.CredentialLifetimeExamples CWE.CredentialLifetimeInterpretation CWE.CredentialLifetimeRuntime in
  let actual := (evaluate .unchecked environment state request).1
  let access : AccessControl Nat := ⟨fun t => 100 ≤ t, fun t => t < 100 + 10,
    fun t => t < 105 ∧ t < 200, fun t => (key, .finite 100 200) ∈ actual.generated ∧ t < 105 ∧ t < 200⟩
  (key, .finite 100 200) ∈ actual.generated ∧ GenerationOfCredentialWithLongExpiration (model bad generated) () ∧
    ∀ t, ¬ ImproperAccessControl access t
) :=
open CWE CWE.CredentialLifetimeExamples in by
  refine ⟨by decide, generation_is_1472, ?_⟩
  apply conformingControl_has_no_improperAccess
  · intro t _ specified
    exact Nat.lt_trans specified.1 (by decide : 105 < 100 + 10)
  · exact fun _ _ effective => effective.2

end VulnologyTests.Proofs.CredentialLifetimeExamples__AuthorizationRules
