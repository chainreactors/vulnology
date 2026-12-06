import Vulnology.CWE.PasswordComparison

namespace VulnologyTests.Proofs.PasswordComparison

theorem case_836_server_only : (
open CWE CWE.PasswordComparison in ∀ {C A T : Type} {r : Receipt C A T}, (∀ d ∈ r.derivations, d.component = r.verifier) → ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication r
) :=
@CWE.PasswordComparison.verifier_only

theorem case_836_to_1390 : (
open CWE CWE.PasswordComparison in ∀ {C A T S E : Type} {r : Receipt C A T} (a : Authentication S A E) (site : S), UseOfPasswordHashInsteadOfPasswordForAuthentication r → a.SiteApplies site → a.claimed site = some r.account → (∀ d ∈ r.derivations, r.flow .client d → r.verifies d.digest → a.check site = some true) → ¬ a.supports site (a.evidence site) r.account → WeakAuthentication a site
) :=
@CWE.PasswordComparison.to_1390

end VulnologyTests.Proofs.PasswordComparison
