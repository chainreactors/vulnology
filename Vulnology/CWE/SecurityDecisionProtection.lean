import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.ProtectionMechanism

namespace CWE.UntrustedSecurityInput

theorem protection_failure_at_effect {Site Field Value Actor Threat Control : Type}
    (m : UntrustedSecurityInput Site Field Value Actor) (defense : Protection Site Threat Control)
    (site : Site) (threat : Threat) (required : defense.required site threat)
    (enforces : ∀ control, defense.definedFor control threat → defense.applied control site →
      defense.sufficient control site threat → m.effect site (m.input.actual site) →
      m.permitted site (m.input.actual site))
    (bypass : m.Bypass site) : ProtectionMechanismFailure defense site threat :=
  Protection.failure_of_unmet_requirement required
    (fun control declared applied adequate => enforces control declared applied adequate bypass.2.2) bypass.2.1

end CWE.UntrustedSecurityInput
