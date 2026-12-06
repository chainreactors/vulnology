import Vulnology.CWE.CriticalStateLocation

namespace VulnologyTests.Proofs.CriticalStateLocation

theorem case_642_critical_state_effect : (
open CWE in ∀ {O D L A B V X : Type} {m : StoredState O D L A B} {v : StateRevision O D L A B V X} {o : O} (_ : m.hiddenEffect v o), ExternalControlOfCriticalStateData m o
) :=
by intro O D L A B V X m v o effect; exact CWE.StoredState.of_hidden (m := m) (v := v) (o := o) (effect := effect)

theorem case_642_inaccessible : (
open CWE in ∀ {O D L A B : Type} {m : StoredState O D L A B} {o : O} (_ : ∀ d l a b, m.stored o d l → m.critical o d → m.permitted o l a b = some false → ¬ m.accessible o l a b), ¬ ExternalControlOfCriticalStateData m o
) :=
by intro O D L A B m o closed; exact CWE.StoredState.no_access (m := m) (o := o) (closed := closed)

end VulnologyTests.Proofs.CriticalStateLocation
