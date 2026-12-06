import Vulnology.CWE.LockProgressInterpretation
import Vulnology.CWE.LockProgressInvariants

/-! All-schedule safety and concrete availability/effects belong together.
These proofs use the actual ordered interpreter and arbitrary initial cells;
they do not classify an empty schedule or an implementation denying all work. -/
namespace CWE.LockProgressSafety

open LockProgressRuntime LockProgressInterpretation

theorem ordered_all_no_833 (cells occurrence) :
    ¬ Deadlock (progress (step .ordered) .ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := ordered_no_833 cells occurrence

theorem ordered_all_no_764 (cells occurrence) :
    ¬ MultipleLocks (accounting (step .ordered) (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := ordered_no_764 cells occurrence

theorem ordered_all_no_765 (cells occurrence) :
    ¬ MultipleUnlocks (accounting (step .ordered) (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := ordered_no_765 cells occurrence

theorem ordered_all_run_controls {cells occurrence schedule final}
    (run : TransitionSystem.Runs (Step .ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) schedule final) :
    OrderedInvariant final := ordered_all_runs run

def firstCompleted (cells : Cells) (occurrence : Nat) : Machine :=
  execute .ordered (orderedRequest cells occurrence) [.first, .first, .first, .first, .first]
    (initial (orderedRequest cells occurrence))

private theorem firstCompleted_primary_value (cells occurrence) :
    (firstCompleted cells occurrence).value .primary = cells.primary + 1 := rfl

private theorem firstCompleted_secondary_value (cells occurrence) :
    (firstCompleted cells occurrence).value .secondary = cells.secondary := rfl

private theorem firstCompleted_first_cursor (cells occurrence) :
    (firstCompleted cells occurrence).first.cursor = 5 := rfl

private theorem firstCompleted_second_cursor (cells occurrence) :
    (firstCompleted cells occurrence).second.cursor = 0 := rfl

private theorem firstCompleted_first_primary_release (cells occurrence) :
    (firstCompleted cells occurrence).primaryMutex.first.held = none := rfl

private theorem firstCompleted_second_primary_release (cells occurrence) :
    (firstCompleted cells occurrence).primaryMutex.second.held = none := rfl

private theorem firstCompleted_first_secondary_release (cells occurrence) :
    (firstCompleted cells occurrence).secondaryMutex.first.held = none := rfl

private theorem firstCompleted_second_secondary_release (cells occurrence) :
    (firstCompleted cells occurrence).secondaryMutex.second.held = none := rfl

private theorem firstCompleted_unhalted (cells occurrence) :
    (firstCompleted cells occurrence).failure = none := rfl

theorem ordered_real_actor_work_and_release (cells occurrence history) :
    let request := orderedRequest cells occurrence
    let final := firstCompleted cells occurrence
    (perform .ordered (some request) [0, 0, 0, 0, 0] history).outcome = .executed final ∧
      final.value .primary = cells.primary + 1 ∧ final.value .secondary = cells.secondary ∧
      final.first.cursor = 5 ∧ final.second.cursor = 0 ∧
      final.primaryMutex.first.held = none ∧ final.primaryMutex.second.held = none ∧
      final.secondaryMutex.first.held = none ∧ final.secondaryMutex.second.held = none ∧
      final.failure = none :=
by
  refine ⟨?_, firstCompleted_primary_value cells occurrence, firstCompleted_secondary_value cells occurrence, firstCompleted_first_cursor cells occurrence, firstCompleted_second_cursor cells occurrence, firstCompleted_first_primary_release cells occurrence, firstCompleted_second_primary_release cells occurrence, firstCompleted_first_secondary_release cells occurrence, firstCompleted_second_secondary_release cells occurrence, firstCompleted_unhalted cells occurrence⟩
  exact ordered_runSchedule_outcome cells occurrence [.first, .first, .first, .first, .first]
    (initial (orderedRequest cells occurrence)) history (ordered_initial cells occurrence)

end CWE.LockProgressSafety
