import Vulnology.CWE.AuthenticationFactorModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationFactorModel__AuthenticationModel

theorem case_308_to_1390_accepted_claim : (
open CWE in ∀ {C F K I : Type} (m : AuthenticationFactors C F K) (a : Authentication (C × List F) I (List F)) (c : C),
  SingleFactorAuthentication m c →
  (∀ basis, m.sufficient c basis → a.Applies (c,basis) ∧ a.evidence (c,basis) = basis ∧ a.check (c,basis) = some true) →
  (∀ basis id, m.multipleRequired c → a.supports (c,basis) basis id →
    ∃ x ∈ basis, ∃ y ∈ basis, m.kind c x ≠ m.kind c y) →
  ∃ basis, m.sufficient c basis ∧ WeakAuthentication a (c,basis)
) :=
open CWE in fun m a c ⟨_,_,required,basis,enough,first,_,oneKind⟩ actual policy => by
  obtain ⟨⟨applies,id,claim⟩,evidence,checked⟩ := actual basis enough
  refine ⟨basis,enough,a.weak_at_claim applies claim checked ?_⟩
  intro support
  rw [evidence] at support
  obtain ⟨x,inX,y,inY,different⟩ := policy basis id required support
  exact different ((oneKind x inX).trans (oneKind y inY).symm)

end VulnologyTests.Proofs.AuthenticationFactorModel__AuthenticationModel
