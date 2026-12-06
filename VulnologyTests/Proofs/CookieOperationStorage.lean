import Vulnology.CWE.CookieOperationStorage

namespace VulnologyTests.Proofs.CookieOperationStorage

theorem case_565_to_642 : (
open CWE in ∀ {U V I X O L A B : Type} {m : CookieOperation U V I X} {i : I} {state : StoredState O (Option V) L A B} {o : O} {l : L} {a : A} {b : B} (bad : RelianceOnCookieWithoutUserValidation m i) (stores : state.stored o (m.setting i) l) (critical : m.critical → state.critical o (m.setting i)) (access : ∀ j, m.relies i j → state.accessible o l a b) (denied : state.permitted o l a b = some false), ExternalControlOfCriticalStateData state o
) :=
by intros; apply CWE.CookieOperation.to_stored_state <;> assumption

end VulnologyTests.Proofs.CookieOperationStorage
