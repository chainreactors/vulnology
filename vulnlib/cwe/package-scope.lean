namespace CWE

/-- Security assumptions are indexed by the protected resource, the package
and the exact objective. Membership confinement concerns every admitted
principal for this objective, not merely the declarations visible in one file. -/
structure PackageBoundary (Resource Package Goal : Type) where
  requires : Resource → Goal → Prop
  packageScope : Resource → Package → Prop
  reliesOnMembership : Resource → Package → Goal → Prop
  confinesMembership : Package → Goal → Prop
  independentControl : Resource → Goal → Prop

def RelianceOnPackageLevelScope (m : PackageBoundary R P G) (r : R) (p : P) (g : G) : Prop :=
  m.requires r g ∧ m.packageScope r p ∧ m.reliesOnMembership r p g ∧
    ¬ m.confinesMembership p g ∧ ¬ m.independentControl r g

namespace PackageBoundary

theorem ordinary_use {m : PackageBoundary R P G} {r p g} (ordinary : ¬ m.requires r g) :
    ¬ RelianceOnPackageLevelScope m r p g := fun h => ordinary h.1

theorem confined_membership {m : PackageBoundary R P G} {r p g} (confined : m.confinesMembership p g) :
    ¬ RelianceOnPackageLevelScope m r p g := fun h => h.2.2.2.1 confined

theorem independent_enforcement {m : PackageBoundary R P G} {r p g} (control : m.independentControl r g) :
    ¬ RelianceOnPackageLevelScope m r p g := fun h => h.2.2.2.2 control

end PackageBoundary
end CWE
