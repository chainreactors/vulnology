import Vulnology.CWE.ClientTrustModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.ClientTrustModel__AuthenticationModel

theorem case_603_to_1390_accepted_claim : (
open CWE in ∀ {S F V A I E : Type} (m : ClientSideAuthentication S F V A I E) (s : S), ∀ (product : Authentication S I E), UseOfClientSideAuthentication m s →
  product.claimed s = m.authentication.authentication.claimed s → product.SiteApplies s →
  (∀ id, m.authentication.establishes s id → product.check s = some true) →
  (∀ id, product.supports s (product.evidence s) id →
    m.authentication.authentication.supports s (m.authentication.authentication.evidence s) id) →
  WeakAuthentication product s
) :=
open CWE in fun m s product ⟨_,_,_,_,_,⟨_,_,id,claim,_,established⟩,unproven⟩ same applies decision support =>
  product.weak_at_claim applies (same.trans claim) (decision id established) (fun accepted => unproven ⟨id,claim,support id accepted⟩)

end VulnologyTests.Proofs.ClientTrustModel__AuthenticationModel
