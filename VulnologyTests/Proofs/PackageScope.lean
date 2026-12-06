import Vulnology.CWE.PackageScope

namespace VulnologyTests.Proofs.PackageScope

theorem case_487_ordinary_use : (
open CWE in ∀ {R P G : Type} {m : PackageBoundary R P G} {r p g}, (¬ m.requires r g) → ¬ RelianceOnPackageLevelScope m r p g
) :=
by intro R P G m r p g h; exact CWE.PackageBoundary.ordinary_use h

theorem case_487_confined_membership : (
open CWE in ∀ {R P G : Type} {m : PackageBoundary R P G} {r p g}, m.confinesMembership p g → ¬ RelianceOnPackageLevelScope m r p g
) :=
by intro R P G m r p g h; exact CWE.PackageBoundary.confined_membership h

theorem case_487_independent_control : (
open CWE in ∀ {R P G : Type} {m : PackageBoundary R P G} {r p g}, m.independentControl r g → ¬ RelianceOnPackageLevelScope m r p g
) :=
by intro R P G m r p g h; exact CWE.PackageBoundary.independent_enforcement h

end VulnologyTests.Proofs.PackageScope
