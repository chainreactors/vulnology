import Vulnology.CWE.CWE302AssumedImmutableAuthentication
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.CWE302AssumedImmutableAuthentication__AuthenticationModel

theorem case_302_to_1390_accepted_claim : (
open CWE in ∀ {S F V I : Type}
    (m : AssumedImmutableAuthentication S F V) (a : Authentication S I (F → V)) (site : S),
  AssumedImmutableAuthenticationData m site → a.Applies site → a.evidence site = m.input.actual site → a.check site = some true →
  (∀ id field alternative, a.supports site (m.input.actual site) id → m.assumedImmutable site field →
    m.input.Depends site field → m.input.feasible site alternative → m.input.canSupply site alternative →
    m.input.SameExcept site field alternative → alternative field = m.input.actual site field) →
  WeakAuthentication a site
) :=
open CWE in fun m a site ⟨_,_,field,assumed,depends,alternative,feasible,supplied,others,different⟩
    ⟨applies,id,claim⟩ evidence checked assurance => by
  apply a.weak_at_claim applies claim checked
  intro support
  rw [evidence] at support
  exact different (assurance id field alternative support assumed depends feasible supplied others)

end VulnologyTests.Proofs.CWE302AssumedImmutableAuthentication__AuthenticationModel
