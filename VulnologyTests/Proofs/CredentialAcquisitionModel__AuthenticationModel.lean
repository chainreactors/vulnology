import Vulnology.CWE.CredentialAcquisitionModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.CredentialAcquisitionModel__AuthenticationModel

theorem case_1391_to_1390_accepted_claim : (
open CWE in ∀ {S D K P I : Type} (m : CredentialAcquisition S D K P) (a : Authentication S I K) (s : S),
  UseOfWeakCredentials m s →
  (∀ k, m.use.Used s k → a.evidence s = k ∧ a.Applies s ∧ a.check s = some true) →
  (∀ k id plan, m.feasible s plan → m.produces s plan = some k → a.supports s k id → m.attackerAuthorized s k) →
  WeakAuthentication a s
) :=
open CWE in fun m a s ⟨k,used,denied,plan,feasible,obtained⟩ observed policy => by
  obtain ⟨evidence,⟨applies,id,claim⟩,accepted⟩ := observed k used
  exact a.weak_at_claim applies claim accepted (fun h => denied (policy k id plan feasible obtained (evidence ▸ h)))

end VulnologyTests.Proofs.CredentialAcquisitionModel__AuthenticationModel
