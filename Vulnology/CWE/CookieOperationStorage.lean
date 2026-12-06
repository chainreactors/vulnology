import Vulnology.CWE.CookieOperation
import Vulnology.CWE.CriticalStateLocation

namespace CWE.CookieOperation

/-- The selected cookie setting is the state actually stored at this
location. Its criticality and denied storage access are separate evidence. -/
theorem to_stored_state {m : CookieOperation U V I X} {i : I} {state : StoredState O (Option V) L A B}
    {o : O} {l : L} {a : A} {b : B} (bad : RelianceOnCookieWithoutUserValidation m i)
    (stores : state.stored o (m.setting i) l)
    (critical : m.critical → state.critical o (m.setting i))
    (access : ∀ j, m.relies i j → state.accessible o l a b)
    (denied : state.permitted o l a b = some false) : ExternalControlOfCriticalStateData state o := by
  obtain ⟨_,crit,_,_,j,change⟩ := bad
  exact ⟨m.setting i,l,a,b,stores,critical crit,access j change,denied⟩

end CWE.CookieOperation
