import Vulnology.CWE.SingletonCreation

namespace VulnologyTests.Proofs.SingletonCreation

theorem singleton_protected_on_every_path : (
open CWE SingletonCreation in ∀ {S E P : Type} (m : SingletonCreation S E P) (i : S), (∀ path, m.creates path → m.guarded path) → (∀ tr s, TransitionSystem.Runs m.step i tr s → m.completed s ≤ 1) → ¬ UnsynchronizedSingletonCreation m ∧ ¬ ImproperSingletonClassCreation m i
) :=
@CWE.SingletonCreation.protected_once

end VulnologyTests.Proofs.SingletonCreation
