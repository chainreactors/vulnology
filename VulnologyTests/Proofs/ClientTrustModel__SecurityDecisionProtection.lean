import Vulnology.CWE.ClientTrustModel
import Vulnology.CWE.SecurityDecisionProtection

namespace VulnologyTests.Proofs.ClientTrustModel__SecurityDecisionProtection

theorem case_602_to_693_required_protection_at_the_observed_effect : (
open CWE in ∀ {S F V A T C : Type} (m : ClientTrust S F V A) (defense : Protection S T C) site threat,
  defense.required site threat →
  (∀ control, defense.definedFor control threat → defense.applied control site → defense.sufficient control site threat →
    m.security.effect site (m.security.input.actual site) → m.security.permitted site (m.security.input.actual site)) →
  ClientSideEnforcementOfServerSideSecurity m site → ProtectionMechanismFailure defense site threat
) :=
fun m defense site threat needed enforces ⟨_, _, _, _, client⟩ =>
  m.security.protection_failure_at_effect defense site threat needed enforces (client.2.1.2.2.2)

theorem case_602_failure_limited_to_the_directed_threat : (
open CWE in ∀ {S F V A T C : Type} (m : ClientTrust S F V A) (defense : Protection S T C) site threat other control,
  threat ≠ other → defense.required site threat →
  (∀ c, defense.definedFor c threat → defense.applied c site → defense.sufficient c site threat →
    m.security.effect site (m.security.input.actual site) → m.security.permitted site (m.security.input.actual site)) →
  defense.definedFor control other → defense.applied control site → defense.sufficient control site other →
  ClientSideEnforcementOfServerSideSecurity m site → ProtectionMechanismFailure defense site threat ∧ ¬ ProtectionMechanismFailure defense site other
) :=
fun m defense site threat other control _ needed enforces defined used sufficient ⟨_, _, _, _, client⟩ =>
  ⟨m.security.protection_failure_at_effect defense site threat needed enforces (client.2.1.2.2.2),
   CWE.Protection.effective defined used sufficient⟩

end VulnologyTests.Proofs.ClientTrustModel__SecurityDecisionProtection
