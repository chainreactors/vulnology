import Vulnology.CWE.AuthenticationPrimaryBypassModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationPrimaryBypassModel__AuthenticationModel

theorem case_305_to_1390_accepted_claim : (
open CWE in ∀ {C X I E A St Cause Out : Type} (m : PrimaryAuthenticationMechanism C X I E A St Cause Out) (c : C),
  AuthenticationBypassByPrimaryWeakness m c →
  (∀ x, m.algorithm.inputAllowed c x → m.admits (m.run c x (m.state c x)) →
    (∃ id, m.execution.authentication.claimed (c,x) = some id) ∧ m.execution.authentication.check (c,x) = some true) →
  ∃ x, m.algorithm.inputAllowed c x ∧ WeakAuthentication m.execution.authentication (c,x)
) :=
open CWE in fun m c ⟨_,_,_,_,x,cause,allowed,site,_,_,unsupported,_,_,_,admitted,_⟩ actual => by
  obtain ⟨claim,checked⟩ := actual x allowed admitted
  exact ⟨x,allowed,weakAuthentication_iff_unsupported_acceptance.mpr ⟨⟨site,claim⟩,checked,unsupported⟩⟩

end VulnologyTests.Proofs.AuthenticationPrimaryBypassModel__AuthenticationModel
