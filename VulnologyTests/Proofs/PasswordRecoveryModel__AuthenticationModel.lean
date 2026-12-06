import Vulnology.CWE.PasswordRecoveryModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.PasswordRecoveryModel__AuthenticationModel

theorem case_640_to_1390_accepted_claim : (
open CWE in ∀ {S I E A Addr K P : Type} [DecidableEq I] [DecidableEq A] (m : PasswordRecovery S I E A Addr K P) (s : S),
  WeakPasswordRecovery m s → ¬ WeakRecoveryQuestion m s → ¬ RecoveryMisdelivery m s →
  ¬ RecoveryResetDenial m s → ¬ RecoveryOriginalPasswordSent m s →
  m.setting.authentication.required s → m.setting.authentication.claimed s = some (m.setting.target s) →
  (m.setting.changed s → m.setting.authentication.check s = some true) → WeakAuthentication m.setting.authentication s
) :=
open CWE in fun m s ⟨⟨⟨scope,reached,_⟩,_,_⟩,cause⟩ question delivery denial exposure required claimed accepted => by
  rcases cause with ⟨change,unverified⟩ | q | d | rate | sent
  · exact m.setting.authentication.weak_at_claim ⟨scope,reached,required⟩ claimed (accepted change) (fun h => unverified ⟨claimed,h⟩)
  · exact False.elim (question q)
  · exact False.elim (delivery d)
  · exact False.elim (denial rate)
  · exact False.elim (exposure sent)

end VulnologyTests.Proofs.PasswordRecoveryModel__AuthenticationModel
