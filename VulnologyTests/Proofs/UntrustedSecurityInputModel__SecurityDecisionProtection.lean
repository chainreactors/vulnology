import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.SecurityDecisionProtection

namespace VulnologyTests.Proofs.UntrustedSecurityInputModel__SecurityDecisionProtection

theorem case_807_to_693_required_protection_at_the_observed_effect : (
open CWE in ∀ {S F V A T C : Type} (m : UntrustedSecurityInput S F V A) (defense : Protection S T C) site threat,
  defense.required site threat →
  (∀ control, defense.definedFor control threat → defense.applied control site → defense.sufficient control site threat →
    m.effect site (m.input.actual site) → m.permitted site (m.input.actual site)) →
  RelianceOnUntrustedInputs m site → ProtectionMechanismFailure defense site threat
) :=
fun m defense site threat needed enforces ⟨_, _, _, caused⟩ =>
  m.protection_failure_at_effect defense site threat needed enforces (caused.2.2.2)

theorem case_807_failure_limited_to_the_directed_threat : (
open CWE in ∀ {S F V A T C : Type} (m : UntrustedSecurityInput S F V A) (defense : Protection S T C) site threat other control,
  threat ≠ other → defense.required site threat →
  (∀ c, defense.definedFor c threat → defense.applied c site → defense.sufficient c site threat →
    m.effect site (m.input.actual site) → m.permitted site (m.input.actual site)) →
  defense.definedFor control other → defense.applied control site → defense.sufficient control site other →
  RelianceOnUntrustedInputs m site → ProtectionMechanismFailure defense site threat ∧ ¬ ProtectionMechanismFailure defense site other
) :=
fun m defense site threat other control _ needed enforces defined used sufficient ⟨_, _, _, caused⟩ =>
  ⟨m.protection_failure_at_effect defense site threat needed enforces (caused.2.2.2),
   CWE.Protection.effective defined used sufficient⟩

end VulnologyTests.Proofs.UntrustedSecurityInputModel__SecurityDecisionProtection
