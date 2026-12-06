import Vulnology.CWE.SearchOrder
import Vulnology.CWE.CriticalStateLocation
import Vulnology.CWE.SphereDefinition

namespace CWE.SearchOrder

/-- The effective path itself must be stored as critical state at a location
accessible to the same external actor under a denied operation. -/
theorem path_to_state {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R}
    {state : StoredState O (List L) Slot A Op} {o : O} (bad : UntrustedSearchPath m a t o)
    (slot : C → Slot) (op : Op)
    (record : ∀ c path, m.path o c = some path → state.stored o path (slot c))
    (critical : ∀ c path, t.critical o → m.path o c = some path → state.critical o path)
    (access : ∀ actor x y l r, a.external o actor → m.changed a o actor x y → t.canSelect o y l r →
      t.outsideProduct o l r → state.accessible o (slot y) actor op ∧ state.permitted o (slot y) actor op = some false) :
    ExternalControlOfCriticalStateData state o := by
  obtain ⟨crit,actor,x,y,path,l,r,ext,change,used,_,selected,outside⟩ := bad
  obtain ⟨reachable,denied⟩ := access actor x y l r ext change selected outside
  exact ⟨path,slot y,actor,op,record y path used,critical y path crit used,reachable,denied⟩

/-- A path can reorder the same members. To transfer the finding, its two
choices must alter a known membership decision of the associated sphere. -/
theorem path_to_definition {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R}
    {sphere : SphereDefinition O A C Member R B} {o : O} (bad : UntrustedSearchPath m a t o)
    (external : ∀ actor, a.external o actor → sphere.external o actor)
    (feasible : ∀ actor c, a.external o actor → a.canSupply o actor c → sphere.canDefine o actor c)
    (decisions : ∀ actor x y l r, a.external o actor → m.changed a o actor x y → t.canSelect o y l r →
      t.outsideProduct o l r → ∃ member b u v, sphere.grants o x member r b = some u ∧
        sphere.grants o y member r b = some v ∧ u ≠ v) :
    ExternalInfluenceOfSphereDefinition sphere o := by
  obtain ⟨_,actor,x,y,_,l,r,ext,change,_,_,selected,outside⟩ := bad
  obtain ⟨member,b,u,v,hx,hy,ne⟩ := decisions actor x y l r ext change selected outside
  exact ⟨actor,x,y,member,r,b,external actor ext,feasible actor x ext change.1,feasible actor y ext change.2.1,
    u,v,hx,hy,ne⟩

theorem transient_path {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R}
    {state : StoredState O (List L) Slot A Op} {o : O} (bad : UntrustedSearchPath m a t o)
    (absent : ∀ path slot, ¬ state.stored o path slot) :
    UntrustedSearchPath m a t o ∧ ¬ ExternalControlOfCriticalStateData state o :=
  ⟨bad,fun ⟨path,slot,_,_,stored,_⟩ => absent path slot stored⟩

theorem unchanged_members {m : SearchOrder O C L} {a : SearchPathAuthority O A C} {t : SearchTarget O C L R}
    {sphere : SphereDefinition O A C Member R B} {o : O} (bad : UntrustedSearchPath m a t o)
    (same : ∀ actor x y member r b, sphere.external o actor → sphere.canDefine o actor x → sphere.canDefine o actor y →
      sphere.grants o x member r b = sphere.grants o y member r b) :
    UntrustedSearchPath m a t o ∧ ¬ ExternalInfluenceOfSphereDefinition sphere o :=
  ⟨bad, SphereDefinition.invariant same⟩

end CWE.SearchOrder
