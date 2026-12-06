import VulnologyExamples.LockProgressExamples
import Vulnology.Mod.LockProgressSafety

namespace VulnologyTests.Proofs.LockProgressExamples__LockProgressSafety

theorem lock_progress_ordered_all_no_833 : (
∀ (cells : CWE.LockProgressRuntime.Cells) (occurrence : Nat),
  ¬CWE.Deadlock
      (CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered)
        CWE.LockProgressRuntime.Mode.ordered (CWE.LockProgressRuntime.orderedRequest cells occurrence))
      (CWE.LockProgressRuntime.initial (CWE.LockProgressRuntime.orderedRequest cells occurrence))
) :=
@CWE.LockProgressSafety.ordered_all_no_833

theorem lock_progress_ordered_all_no_764 : (
∀ (cells : CWE.LockProgressRuntime.Cells) (occurrence : Nat),
  ¬CWE.MultipleLocks
      (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered)
        (CWE.LockProgressRuntime.orderedRequest cells occurrence))
      (CWE.LockProgressRuntime.initial (CWE.LockProgressRuntime.orderedRequest cells occurrence))
) :=
@CWE.LockProgressSafety.ordered_all_no_764

theorem lock_progress_ordered_all_no_765 : (
∀ (cells : CWE.LockProgressRuntime.Cells) (occurrence : Nat),
  ¬CWE.MultipleUnlocks
      (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered)
        (CWE.LockProgressRuntime.orderedRequest cells occurrence))
      (CWE.LockProgressRuntime.initial (CWE.LockProgressRuntime.orderedRequest cells occurrence))
) :=
@CWE.LockProgressSafety.ordered_all_no_765

theorem lock_progress_ordered_all_run_controls : (
∀ {cells : CWE.LockProgressRuntime.Cells} {occurrence : Nat}
  {schedule : List CWE.LockProgressRuntime.Actor} {final : CWE.LockProgressRuntime.Machine},
  TransitionSystem.Runs
      (CWE.LockProgressRuntime.Step CWE.LockProgressRuntime.Mode.ordered
        (CWE.LockProgressRuntime.orderedRequest cells occurrence))
      (CWE.LockProgressRuntime.initial (CWE.LockProgressRuntime.orderedRequest cells occurrence)) schedule final →
    CWE.LockProgressRuntime.OrderedInvariant final
) :=
@CWE.LockProgressSafety.ordered_all_run_controls

theorem lock_progress_ordered_real_actor_work_and_release : (
∀ (cells : CWE.LockProgressRuntime.Cells)
  (occurrence : Nat) (history : List CWE.LockProgressRuntime.Audit),
  let request := CWE.LockProgressRuntime.orderedRequest cells occurrence;
  let final := CWE.LockProgressSafety.firstCompleted cells occurrence;
  (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.ordered (some request) [0, 0, 0, 0, 0]
          history).outcome =
      CWE.LockProgressRuntime.Outcome.executed final ∧
    final.value CWE.SynchronizationRuntime.Resource.primary = cells.primary + 1 ∧
      final.value CWE.SynchronizationRuntime.Resource.secondary = cells.secondary ∧
        final.first.cursor = 5 ∧
          final.second.cursor = 0 ∧
            final.primaryMutex.first.held = none ∧
              final.primaryMutex.second.held = none ∧
                final.secondaryMutex.first.held = none ∧ final.secondaryMutex.second.held = none ∧ final.failure = none
) :=
@CWE.LockProgressSafety.ordered_real_actor_work_and_release

end VulnologyTests.Proofs.LockProgressExamples__LockProgressSafety
