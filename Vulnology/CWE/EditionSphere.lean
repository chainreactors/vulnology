import Vulnology.CWE.SphereDefinition

namespace CWE.SphereDefinition

/-- One reader's permission to see each section under either publication.
The reader and the actor supplying the policy are distinct roles. -/
def editions (external : Prop) (granted : Bool → Prop) (visible : Bool → R → Option Bool) :
    SphereDefinition Unit Unit Bool Unit R Unit where
  external _ _ := external
  canDefine _ _ := granted
  grants _ c _ r _ := visible c r

theorem editions_iff (external : Prop) (granted : Bool → Prop) (visible : Bool → R → Option Bool) :
    ExternalInfluenceOfSphereDefinition (editions external granted visible) () ↔
      external ∧ granted false ∧ granted true ∧
      ∃ r x y, visible false r = some x ∧ visible true r = some y ∧ x ≠ y := by
  constructor
  · rintro ⟨_,a,b,_,r,_,ext,ga,gb,x,y,hx,hy,ne⟩
    change visible a r = some x at hx
    change visible b r = some y at hy
    cases a <;> cases b
    · exact (ne (Option.some.inj (hx.symm.trans hy))).elim
    · exact ⟨ext,ga,gb,r,x,y,hx,hy,ne⟩
    · exact ⟨ext,gb,ga,r,y,x,hy,hx,Ne.symm ne⟩
    · exact (ne (Option.some.inj (hx.symm.trans hy))).elim
  · rintro ⟨ext,ga,gb,r,x,y,hx,hy,ne⟩
    exact ⟨(),false,true,(),r,(),ext,ga,gb,x,y,hx,hy,ne⟩

end CWE.SphereDefinition
