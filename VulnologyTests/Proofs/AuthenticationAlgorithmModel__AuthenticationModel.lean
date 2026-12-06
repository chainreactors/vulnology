import Vulnology.CWE.AuthenticationAlgorithmModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationAlgorithmModel__AuthenticationModel

theorem case_303_to_1390_accepted_claim : (
open CWE in ∀ {C X I E : Type} (m : AuthenticationAlgorithm C X Bool) (a : Authentication (C × X) I E) (c : C),
  IncorrectAuthenticationAlgorithm m c →
  (∀ x, m.inputAllowed c x → a.Applies (c,x) ∧ a.check (c,x) = some (m.implementation c x)) →
  (∀ x, m.inputAllowed c x → m.reference c x = true → m.implementation c x = true) →
  (∀ x, m.inputAllowed c x → a.Proven (c,x) → m.reference c x = true) →
  ∃ x, m.inputAllowed c x ∧ WeakAuthentication a (c,x)
) :=
open CWE in fun m a c ⟨_,_,x,allowed,different⟩ observed preserves approved => by
  obtain ⟨applies,check⟩ := observed x allowed
  have denied : m.reference c x ≠ true := fun permitted => different ((preserves x allowed permitted).trans permitted.symm)
  have yes : m.implementation c x = true := by
    cases actual : m.implementation c x with
    | true => rfl
    | false =>
      cases reference : m.reference c x with
      | true => exact False.elim (denied reference)
      | false => exact False.elim (different (actual.trans reference.symm))
  exact ⟨x,allowed,weakAuthentication_iff_unsupported_acceptance.mpr
    ⟨applies,check.trans (congrArg some yes),fun proven => denied (approved x allowed proven)⟩⟩

end VulnologyTests.Proofs.AuthenticationAlgorithmModel__AuthenticationModel
