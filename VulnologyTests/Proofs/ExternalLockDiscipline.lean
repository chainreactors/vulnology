import Vulnology.CWE.ExternalLockDiscipline

namespace VulnologyTests.Proofs.ExternalLockDiscipline

theorem case_412_checked_absent : (
open CWE CWE.LockControl in UnrestrictedExternallyAccessibleLock (exampleControl false) () [⟨(),(),false⟩]
) :=
(CWE.LockControl.observed_iff _ _).2 rfl

theorem case_412_incorrect_query : (
open CWE CWE.LockControl in ¬ UnrestrictedExternallyAccessibleLock (exampleControl true) () [⟨(),(),false⟩]
) :=
fun bad => Bool.false_ne_true (((CWE.LockControl.observed_iff _ _).1 bad).symm)

theorem case_412_no_unexpected_execution : (
open CWE CWE.LockControl in ∃ p : LockingDiscipline Unit Unit Unit Bool, UnrestrictedExternallyAccessibleLock (exampleControl false) () [⟨(),(),false⟩] ∧ ¬ ImproperLocking p ()
) :=
CWE.LockControl.unexercised_capability

theorem case_412_discipline_with_effect : (
open CWE CWE.LockControl in ∀ {L T A S E : Type} {m : LockControl L T A} (p : LockingDiscipline S E L A) {lock : L} {checks : List (LockPresenceObservation L T)} (initial : S), (∀ c ∈ checks, c.lock = lock → m.state lock c.moment = some c.present → ∀ a, m.influences lock c.moment a → ¬ m.inSphere lock c.moment a → ∃ trace here, TransitionSystem.Runs p.step initial trace here ∧ p.inScope lock ∧ p.involved here lock a ∧ (p.controlled here lock a → m.inSphere lock c.moment a) ∧ p.unexpected here lock a) → UnrestrictedExternallyAccessibleLock m lock checks → ImproperLocking p initial
) :=
@CWE.LockControl.to_discipline

end VulnologyTests.Proofs.ExternalLockDiscipline
