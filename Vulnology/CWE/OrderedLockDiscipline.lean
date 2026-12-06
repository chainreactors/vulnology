import Vulnology.CWE.LockProgressModel
import Vulnology.CWE.SynchronizationModel

namespace CWE

def LockProgress.orderedDiscipline (p : LockProgress S E R A) (rank : S → A → Nat) : LockingDiscipline S E R A where
  step := p.step
  inScope := p.inScope
  involved state r a := p.waiting state a r ∧ ∃ holder, a ≠ holder ∧ p.owns state holder r
  controlled state r a := ∀ holder, a ≠ holder → p.owns state holder r → rank state a < rank state holder
  unexpected state r a := p.operational state ∧ p.necessary state a r ∧ ¬ p.CanProgress state a

theorem LockProgress.deadlock_violates_order {p : LockProgress S E R A} {rank : S → A → Nat} {start : S}
    (deadlocked : Deadlock p start) : ImproperLocking (p.orderedDiscipline rank) start := by
  obtain ⟨events, state, run, operational, actors, _, multiple, blocked⟩ := deadlocked
  cases actors with
  | nil => simp at multiple
  | cons head tail =>
    let ranks := (head :: tail).map (rank state)
    have headRank : rank state head ∈ ranks := List.mem_map.mpr ⟨head, by simp, rfl⟩
    obtain ⟨maximum, measured⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem headRank)
    obtain ⟨present, maximal⟩ := List.max?_eq_some_iff'.mp measured
    obtain ⟨a, member, highest⟩ := List.mem_map.mp present
    obtain ⟨⟨holder, r, holderMember, different, inScope, waiting, required, owned⟩, stuck⟩ := blocked a member
    refine ⟨events, state, run, r, a, inScope, ⟨waiting, holder, different, owned⟩, ?_, operational, required, stuck⟩
    intro ordered
    have cannotRise := maximal (rank state holder) (List.mem_map.mpr ⟨holder, holderMember, rfl⟩)
    exact (Nat.not_lt_of_ge (highest ▸ cannotRise)) (ordered holder different owned)

end CWE
