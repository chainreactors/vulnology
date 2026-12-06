import Vulnology.CWE.AspnetDebugBinary

namespace VulnologyTests.Proofs.AspnetDebugBinary

theorem case_11_same_component_and_binary : (
open CWE in ∀ {C B : Type} (p : ProductBinaries C B), AspNetComponentContainsDebugBinary p ↔ ∃ c b, p.includesComponent c ∧ p.aspnet c ∧ p.contains c b ∧ p.debugBuild b
) :=
fun {_ _} _ => Iff.rfl

theorem case_11_other_component : (
open CWE in ¬ AspNetComponentContainsDebugBinary (⟨fun _ => True, fun c => c = true, fun c _ => c = false, fun _ => True⟩ : ProductBinaries Bool Unit)
) :=
by rintro ⟨_, _, _, rfl, h, _⟩; contradiction

end VulnologyTests.Proofs.AspnetDebugBinary
