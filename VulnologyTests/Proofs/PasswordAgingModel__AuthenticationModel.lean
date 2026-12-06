import Vulnology.Mod.PasswordAgingModel
import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.PasswordAgingModel__AuthenticationModel

theorem case_262_to_1390_accepted_claim : (
open CWE in ∀ {C I K T : Type} (age : PasswordAging C I K T) (a : Authentication C I K) (s : C),
  NotUsingPasswordAging age s → a.SiteApplies s → a.claimed s = some (age.subject s) → a.evidence s = age.credential s →
  a.check s = some true → (a.supports s (age.credential s) (age.subject s) → age.mechanismInPlace s (age.subject s) (age.credential s)) → WeakAuthentication a s
) :=
open CWE in fun age a s missing applies claim evidence accepted valid => a.weak_at_claim applies claim accepted
  (fun supported => missing.2 (valid (evidence ▸ supported)))

theorem case_263_to_1390_accepted_claim : (
open CWE in ∀ {C I K T : Type} (age : PasswordAging C I K T) (a : Authentication C I K) (s : C),
  LongPasswordAgingExpiration age s → a.SiteApplies s → a.claimed s = some (age.subject s) → a.evidence s = age.credential s →
  a.check s = some true → (a.supports s (age.credential s) (age.subject s) → ∀ period, age.actualPeriod s (age.subject s) (age.credential s) period → ¬ age.tooLong s (age.subject s) (age.credential s) period) → WeakAuthentication a s
) :=
open CWE in fun age a s ⟨_,_,period,actual,tooLong⟩ applies claim evidence accepted valid =>
  a.weak_at_claim applies claim accepted (fun supported => valid (evidence ▸ supported) period actual tooLong)

end VulnologyTests.Proofs.PasswordAgingModel__AuthenticationModel
