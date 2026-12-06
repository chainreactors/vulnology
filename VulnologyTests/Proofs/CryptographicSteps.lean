import Vulnology.CWE.CryptographicSteps

namespace VulnologyTests.Proofs.CryptographicSteps

theorem case_325_repair_only_omissions : (
open CWE CWE.CryptographicSteps in ∀ {S : Type} {r xs : List S}, r ∈ repairs xs ↔ r.Sublist xs
) :=
@CWE.CryptographicSteps.mem_repairs

theorem case_325_independent_loss : (
open CWE CWE.CryptographicSteps in ∀ {S G : Type} [DecidableEq S] {m : CryptographicSteps S G}, (∀ r ∈ repairs m.omitted, ∀ g ∈ m.advertised, m.provides r g → m.provides [] g) → ¬ MissingCryptographicStep m
) :=
@CWE.CryptographicSteps.unrelated_loss

end VulnologyTests.Proofs.CryptographicSteps
