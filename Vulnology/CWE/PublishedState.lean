import Vulnology.CWE.CriticalStateLocation

namespace CWE.StoredState

/-- One reviewed state location and operation. The source supplies the read
result; the caller supplies state classification, actor reach and permission. -/
def snapshot (read : Option V) (expected : V) (critical reachable : Prop) (permission : Option Bool) :
    StoredState Unit Unit Unit Unit Unit where
  stored _ _ _ := read = some expected
  critical _ _ := critical
  accessible _ _ _ _ := reachable
  permitted _ _ _ _ := permission

theorem snapshot_iff (read : Option V) (expected : V) (critical reachable : Prop) (permission : Option Bool) :
    ExternalControlOfCriticalStateData (snapshot read expected critical reachable permission) () ↔
      read = some expected ∧ critical ∧ reachable ∧ permission = some false := by
  simp [ExternalControlOfCriticalStateData, exposed, snapshot]

/-- The reviewed actor performed the publication by the operation in the
snapshot. Merely comparing two published records does not identify an author. -/
def replacement (before after : Option V) (performed : Prop) (observed : Option Bool) (decision : V → Option X) :
    StateRevision Unit Unit Unit Unit Unit V X where
  replaced _ _ _ _ _ old new := performed ∧ before = some old ∧ after = some new
  detected _ _ _ _ _ := observed
  decision _ _ _ := decision

theorem replaced_iff (m : StoredState Unit Unit Unit Unit Unit) (old new : V) (performed : Prop)
    (observed : Option Bool) (use : V → Option X) :
    m.hiddenEffect (replacement (some old) (some new) performed observed use) () ↔
      m.exposed () () () () () ∧ performed ∧ old ≠ new ∧ observed = some false ∧
      ∃ x y, use old = some x ∧ use new = some y ∧ x ≠ y := by
  constructor
  · rintro ⟨_,_,_,_,a,b,x,y,exposed,⟨attributed,ha,hb⟩,different,unseen,hx,hy,distinct⟩
    cases ha; cases hb
    exact ⟨exposed,attributed,different,unseen,x,y,hx,hy,distinct⟩
  · rintro ⟨exposed,attributed,different,unseen,x,y,hx,hy,distinct⟩
    exact ⟨(),(),(),(),old,new,x,y,exposed,⟨attributed,rfl,rfl⟩,different,unseen,hx,hy,distinct⟩

end CWE.StoredState
