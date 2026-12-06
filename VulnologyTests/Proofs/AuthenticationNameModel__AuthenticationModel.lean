import Vulnology.CWE.AuthenticationNameModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationNameModel__AuthenticationModel

theorem case_289_to_1390_accepted_claim : (
open CWE in ∀ {C N T I E : Type} (m : AuthenticationNames C N T I E) (c : C),
  ImproperAlternateNameAuthentication m c →
  (∀ n, m.available c n → m.authentication.SiteApplies (c,n) →
    (∃ id, m.authentication.claimed (c,n) = some id) ∧ (∃ v, m.authentication.check (c,n) = some v)) →
  ∃ n, m.available c n ∧ WeakAuthentication m.authentication (c,n)
) :=
open CWE in fun m c ⟨_,original,n,target,_,_,_,available,required,wrong⟩ observed => by
  obtain ⟨claim,checked⟩ := observed n available required
  exact ⟨n,available,⟨required,claim⟩,checked,wrong⟩

end VulnologyTests.Proofs.AuthenticationNameModel__AuthenticationModel
