import Vulnology.CWE.PasswordSettingModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.PasswordSettingModel__AuthenticationModel

theorem case_620_to_1390_accepted_claim : (
open CWE in ∀ {S I E : Type} (setting : PasswordSetting S I E) (s : S), UnverifiedPasswordChange setting s →
  setting.authentication.required s → setting.authentication.claimed s = some (setting.target s) →
  (setting.changed s → setting.authentication.check s = some true) → WeakAuthentication setting.authentication s
) :=
open CWE in fun setting s ⟨⟨scope,reached,_⟩,changed,unverified⟩ required claim accepted =>
  setting.authentication.weak_at_claim ⟨scope,reached,required⟩ claim (accepted changed) (fun support => unverified ⟨claim,support⟩)

end VulnologyTests.Proofs.PasswordSettingModel__AuthenticationModel
