import Vulnology.CWE.SynchronizationModel

namespace VulnologyTests.Proofs.SynchronizationModel

theorem lock_discipline_enforced_throughout_scope : (
open CWE in ∀ {S E R A : Type} {p : LockingDiscipline S E R A} {start : S},
  (∀ events state, TransitionSystem.Runs p.step start events state →
    ∀ r a, p.inScope r → p.involved state r a → p.controlled state r a) → ¬ ImproperLocking p start
) :=
@CWE.lockContractEnforced_excludes_improperLocking

theorem case_820_to_662_uncoordinated_exclusive_use : (
open CWE in ∀ {S E R A : Type} (p : SynchronizationProtocol S E R A) (start : S),
  (∀ r, p.requiresCoordination r → p.requiresExclusive r) →
  (∀ s r a, p.used s r a → ¬ p.attempted s r a → ∃ other, a ≠ other ∧ p.overlaps s r a other) →
  MissingSynchronization p start → ImproperSynchronization p start
) :=
open CWE in fun p start exclusive collision ⟨events, state, run, r, a, scope, shared, required, used, absent⟩ => by
  obtain ⟨other, different, overlap⟩ := collision state r a used absent
  exact ⟨events, state, run, fun safe => different (safe r scope shared (exclusive r required) a other overlap)⟩

theorem case_662_exclusive_use_on_every_reachable_state : (
open CWE in ∀ {S E R A : Type} (p : SynchronizationProtocol S E R A) (start : S),
  (∀ events state, TransitionSystem.Runs p.step start events state → ∀ r, p.inScope r → p.shared r → p.requiresExclusive r →
    p.Exclusive state r) → ¬ ImproperSynchronization p start
) :=
open CWE in fun p start exclusive ⟨events, state, run, conflict⟩ => conflict (exclusive events state run)

theorem case_821_to_662_coordination_by_exclusion : (
open CWE in ∀ {S E R A : Type} (p : SynchronizationProtocol S E R A) (start : S),
  (∀ r, p.requiresCoordination r → p.requiresExclusive r) →
  (∀ s r, p.Exclusive s r → p.coordinated s r) → IncorrectSynchronization p start → ImproperSynchronization p start
) :=
open CWE in fun p start exclusive sufficient ⟨_, _, _, r, _, scope, shared, required, _, _, incomplete⟩ => by
  apply Classical.byContradiction
  intro safe
  apply incomplete
  intro events state run
  apply sufficient
  intro a b overlap
  apply Classical.byContradiction
  intro different
  exact safe ⟨events, state, run, fun invariant => different (invariant r scope shared (exclusive r required) a b overlap)⟩

theorem case_667_to_662_lock_covers_overlapping_resource : (
open CWE in ∀ {S E L R A : Type} (locks : LockingDiscipline S E L A) (p : SynchronizationProtocol S E R A)
    (resource : L → R) (start : S),
  locks.step = p.step →
  (∀ l, locks.inScope l → p.inScope (resource l) ∧ p.shared (resource l) ∧ p.requiresExclusive (resource l)) →
  (∀ s l a, locks.involved s l a → ¬ locks.controlled s l a → locks.unexpected s l a →
    ∃ other, a ≠ other ∧ p.overlaps s (resource l) a other) →
  ImproperLocking locks start → ImproperSynchronization p start
) :=
open CWE in fun locks p resource start same protects collision ⟨events, state, run, lock, actor, member, involved, invalid, outcome⟩ => by
  obtain ⟨scope, shared, exclusive⟩ := protects lock member
  obtain ⟨other, different, overlap⟩ := collision state lock actor involved invalid outcome
  rw [same] at run
  exact ⟨events, state, run, fun safe => different (safe _ scope shared exclusive actor other overlap)⟩

end VulnologyTests.Proofs.SynchronizationModel
