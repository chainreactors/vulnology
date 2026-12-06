import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.ProtectionMechanism

namespace VulnologyTests.Proofs.DataProtectionModel__ProtectionMechanism

theorem case_311_to_693_required_encryption_at_selected_boundary : (
open CWE in ∀ {O I C R H T D : Type} (m : DataHandling O I C R H) (defense : Protection O T D) o threat,
  defense.required o threat →
  (∀ d, defense.definedFor d threat → defense.applied d o → defense.sufficient d o threat →
    ∀ carrier location, m.Present o carrier location → m.Relevant o → m.encryptedBefore o carrier location (m.information o)) →
  MissingEncryptionOfSensitiveData m o → ProtectionMechanismFailure defense o threat
) :=
fun m defense o threat required secure ⟨c, loc, present, relevant, missing⟩ =>
  CWE.Protection.failure_of_unmet_requirement required
    (fun d declared applied adequate => secure d declared applied adequate c loc present relevant) missing

end VulnologyTests.Proofs.DataProtectionModel__ProtectionMechanism
