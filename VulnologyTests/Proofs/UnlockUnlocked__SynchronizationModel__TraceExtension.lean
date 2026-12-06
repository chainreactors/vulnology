import Vulnology.CWE.UnlockUnlocked
import Vulnology.CWE.SynchronizationModel
import Vulnology.Theories.TraceExtension

namespace VulnologyTests.Proofs.UnlockUnlocked__SynchronizationModel__TraceExtension

theorem case_832_to_667_unexpected_unowned_release : (
open CWE in ∀ {S E R A : Type} (u : UnlockProtocol S E R A) (p : LockingDiscipline S E R A) (start : S),
  u.step = p.step →
  (∀ s e t r a, u.attemptedUnlock s e t r a → p.inScope r ∧ p.involved t r a) →
  (∀ s e t r a, u.attemptedUnlock s e t r a → u.knownUnlocked s r → ¬ p.controlled t r a ∧ p.unexpected t r a) →
  UnlockOfUnlockedResource u start → ImproperLocking p start
) :=
open CWE in fun u p start same recorded violation ⟨events, s, e, t, r, a, run, step, attempted, unowned⟩ => by
  obtain ⟨inScope, involved⟩ := recorded s e t r a attempted
  have reached := run.snoc step
  rw [same] at reached
  exact ⟨events ++ [e], t, reached, r, a, inScope, involved, violation s e t r a attempted unowned⟩

end VulnologyTests.Proofs.UnlockUnlocked__SynchronizationModel__TraceExtension
