import Vulnology.Mod.PasswordAgingModel
import Vulnology.CWE.CredentialLifetimeModel

namespace VulnologyTests.Proofs.PasswordAgingModel__CredentialLifetimeModel

theorem case_262_to_1472_known_nonexpiring_credential : (
open CWE in ∀ {S U C P : Type} (aging : PasswordAging S U C P) (lifetime : CredentialLifetime S C P) (s : S),
  (aging.inScope s → lifetime.inScope s) →
  (lifetime.generates s (aging.credential s) ∨ lifetime.relies s (aging.credential s)) →
  (lifetime.period s (aging.credential s) ≠ none → aging.mechanismInPlace s (aging.subject s) (aging.credential s)) →
  NotUsingPasswordAging aging s → GenerationOfCredentialWithLongExpiration lifetime s
) :=
open CWE in fun aging lifetime s applicable active tracks ⟨inScope, missing⟩ => by
  refine ⟨applicable inScope.1, aging.credential s, active, Or.inl ?_⟩
  apply Classical.byContradiction
  intro period
  exact missing (tracks period)

theorem case_263_to_1472_bound_original_period : (
open CWE in ∀ {S U C P : Type} (aging : PasswordAging S U C P) (lifetime : CredentialLifetime S C P) (s : S),
  (aging.inScope s → lifetime.inScope s) →
  (lifetime.generates s (aging.credential s) ∨ lifetime.relies s (aging.credential s)) →
  (∀ p, aging.actualPeriod s (aging.subject s) (aging.credential s) p → lifetime.period s (aging.credential s) = some p) →
  (∀ p, aging.tooLong s (aging.subject s) (aging.credential s) p → lifetime.tooLong s (aging.credential s) p) →
  LongPasswordAgingExpiration aging s → GenerationOfCredentialWithLongExpiration lifetime s
) :=
open CWE in fun aging lifetime s applicable active measured judged ⟨inScope, _, p, period, excessive⟩ =>
  ⟨applicable inScope.1, aging.credential s, active, Or.inr ⟨p, measured p period, judged p excessive⟩⟩

end VulnologyTests.Proofs.PasswordAgingModel__CredentialLifetimeModel
