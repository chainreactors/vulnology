import Vulnology.CWE.AspnetDebugRelease

namespace VulnologyTests.Proofs.AspnetDebugRelease

theorem case_11_to_489 : (
open CWE in ∀ {C B L : Type} {p : ProductBinaries C B} (release : DebugRelease L) (sites : C → B → List (DebugSite L)), AspNetComponentContainsDebugBinary p → release.released = true → (∀ c b s, p.includesComponent c → p.contains c b → s ∈ sites c b → s ∈ release.sites) → (∀ c b, p.aspnet c → p.debugBuild b → ∃ s ∈ sites c b, s.debugging = true ∧ (s.enabled = true ∨ s.active = true)) → ActiveDebugCode release
) :=
fun release sites bad shipped included live => CWE.ProductBinaries.release_site release sites bad shipped included live

theorem case_11_dormant_binary : (
open CWE in ∃ (p : ProductBinaries Unit Unit) (release : DebugRelease Unit), AspNetComponentContainsDebugBinary p ∧ release.released = true ∧ ¬ ActiveDebugCode release
) :=
CWE.ProductBinaries.dormant_binary

end VulnologyTests.Proofs.AspnetDebugRelease
