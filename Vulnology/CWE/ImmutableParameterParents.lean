import Vulnology.CWE.AssumedImmutableData
import Vulnology.CWE.ImmutableWebParameter
import Vulnology.CWE.CriticalStateLocation

namespace CWE.WebParameter

theorem to_modification {m : WebParameter I V} {adversarial : Prop} {effective : I → Option V}
    (bad : ExternalControlOfAssumedImmutableWebParameter m) (actor : adversarial)
    (commits : ∀ i v, m.element.feasible i → m.supplied i = some v → m.admitted i = some v → effective i = some v) :
    ModificationOfAssumedImmutableData m.element adversarial effective := by
  obtain ⟨_,_,fixed,i,v,reachable,⟨offered,accepted⟩,ne⟩ := bad
  exact ⟨actor,fixed,i,v,reachable,commits i v reachable offered accepted,ne⟩

theorem to_critical_state {m : WebParameter I V} {state : StoredState O D L A B}
    {o : O} {d : D} {l : L} {a : A} {b : B} (bad : ExternalControlOfAssumedImmutableWebParameter m)
    (stored : state.stored o d l) (critical : state.critical o d)
    (access : ∀ i v, m.element.feasible i → m.supplied i = some v → m.admitted i = some v →
      v ≠ m.element.original → state.accessible o l a b) (denied : state.permitted o l a b = some false) :
    ExternalControlOfCriticalStateData state o := by
  obtain ⟨_,_,_,i,v,reachable,⟨offered,accepted⟩,ne⟩ := bad
  exact ⟨d,l,a,b,stored,critical,access i v reachable offered accepted ne,denied⟩

end CWE.WebParameter
