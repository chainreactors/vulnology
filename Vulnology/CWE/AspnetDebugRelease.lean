import Vulnology.CWE.AspnetDebugBinary
import Vulnology.CWE.ActiveDebugCode

namespace CWE
namespace ProductBinaries

theorem release_site {C B L : Type} {p : ProductBinaries C B} (release : DebugRelease L)
    (binarySites : C → B → List (DebugSite L))
    (bad : AspNetComponentContainsDebugBinary p) (shipped : release.released = true)
    (includedSite : ∀ c b s, p.includesComponent c → p.contains c b → s ∈ binarySites c b → s ∈ release.sites)
    (liveSite : ∀ c b, p.aspnet c → p.debugBuild b →
      ∃ s ∈ binarySites c b, s.debugging = true ∧ (s.enabled = true ∨ s.active = true)) :
    ActiveDebugCode release := by
  obtain ⟨c,b,included,web,contains,debug⟩ := bad
  obtain ⟨s, member, live⟩ := liveSite c b web debug
  exact (DebugRelease.active_iff release).mpr ⟨shipped, s, includedSite c b s included contains member, live⟩

theorem dormant_binary :
    ∃ (p : ProductBinaries Unit Unit) (release : DebugRelease Unit),
      AspNetComponentContainsDebugBinary p ∧ release.released = true ∧ ¬ ActiveDebugCode release := by
  refine ⟨⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ => True⟩,
    ⟨true, [⟨(),true,false,false⟩]⟩, ⟨(),(),trivial,trivial,trivial,trivial⟩, rfl, ?_⟩
  decide

end ProductBinaries
end CWE
