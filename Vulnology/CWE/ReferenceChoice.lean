import Vulnology.CWE.ExternalReference
import Vulnology.CWE.EffectiveChoice

namespace CWE.EffectiveChoice

/-- Interpret the effective value as the name used at the second of two
externally available choices. Resolution and scope are supplied independently. -/
def asReference (r : ReferenceResolution C N R) (external : A → Prop)
    (canSupply : A → C → Prop) (effective : C → Option N) : ControlledReference C N R where
  reference := r
  externallyControlled c n := effective c = some n ∧ ∃ u a, external u ∧ Changes (canSupply u) effective a c

/-- Both choices may affect a name while every resulting resource remains
inside its sphere. A transfer needs the used resolution of the selected name. -/
theorem used_outside {r : ReferenceResolution C N R} {external : A → Prop}
    {canSupply : A → C → Prop} {effective : C → Option N} {u a b}
    (actor : external u) (change : Changes (canSupply u) effective a b)
    {n x} (scope : r.inScope b) (selected : effective b = some n)
    (supplied : r.supplied b n) (resolved : r.resolves b n x) (used : r.uses b n x)
    (outside : ¬ r.intended b x) :
    ExternallyControlledReferenceToAnotherSphere (asReference r external canSupply effective) b :=
  ⟨n,x,scope,supplied,⟨selected,u,a,actor,change⟩,resolved,used,outside⟩

theorem Changes.reverse {canSupply : C → Prop} {effective : C → Option N} {a b}
    (h : Changes canSupply effective a b) : Changes canSupply effective b a := by
  obtain ⟨left,right,x,y,hx,hy,ne⟩ := h
  exact ⟨right,left,y,x,hy,hx,ne.symm⟩

end CWE.EffectiveChoice
