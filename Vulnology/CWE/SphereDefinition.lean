import Vulnology.CWE.EffectiveChoice

namespace CWE

/-- The occurrence fixes a sphere and its configuration. The decision is what
its effective definition grants a member for a resource and a behavior.
Unknown decisions contribute no evidence of a change. -/
structure SphereDefinition (Occurrence Actor Choice Member Resource Behavior : Type) where
  external : Occurrence → Actor → Prop
  canDefine : Occurrence → Actor → Choice → Prop
  grants : Occurrence → Choice → Member → Resource → Behavior → Option Bool

variable {O A C M R B : Type}

def SphereDefinition.alters (m : SphereDefinition O A C M R B) (o : O) (a : A) (x y : C)
    (member : M) (resource : R) (behavior : B) : Prop :=
  EffectiveChoice.Changes (m.canDefine o a) (fun c => m.grants o c member resource behavior) x y

def ExternalInfluenceOfSphereDefinition (m : SphereDefinition O A C M R B) (o : O) : Prop :=
  ∃ a x y member resource behavior, m.external o a ∧ m.alters o a x y member resource behavior

theorem SphereDefinition.invariant {m : SphereDefinition O A C M R B} {o : O}
    (stable : ∀ a x y member r b, m.external o a → m.canDefine o a x → m.canDefine o a y →
      m.grants o x member r b = m.grants o y member r b) : ¬ ExternalInfluenceOfSphereDefinition m o := by
  rintro ⟨a,x,y,member,r,b,ext,gx,gy,u,v,hx,hy,diff⟩
  have agree := stable a x y member r b ext gx gy
  exact diff (Option.some.inj (hx.symm.trans (agree.trans hy)))

end CWE
