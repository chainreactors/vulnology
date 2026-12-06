import Vulnology.CWE.ExceptionContinuation
import Vulnology.Mod.ExceptionHandling

namespace VulnologyTests.Proofs.ExceptionContinuation__ExceptionHandling

theorem case_248_and_705_observed_stop_violates_required_recovery_destination : (
open CWE CWE.ExceptionExamples in let m := exceptions uncaught
  let next : Option Error → Error → Option (Option Response) := fun _ _ => some none
  let permitted := fun (_ : Option Error) (_ : Error) (d : Option Response) => d = some .retry
  UncaughtException m (some .denied) ∧ IncorrectControlFlowScoping (m.continuation next permitted) (some .denied)
) :=
open CWE CWE.ExceptionExamples in by
  refine ⟨thrown_uncaught, ExceptionDispatch.uncaught_implies_incorrectContinuation thrown_uncaught ?_ ?_⟩
  · exact fun _ _ _ => ⟨none, rfl⟩
  · intro _ d _ reached allowed
    have stopped : none = d := Option.some.inj reached
    cases stopped.trans allowed

theorem case_248_uncaught_with_permitted_propagation_to_outer_location : (
open CWE CWE.ExceptionExamples in let m := exceptions uncaught
  let next : Option Error → Error → Option (Option Response) := fun _ _ => some (some .continueWork)
  let permitted := fun (_ : Option Error) (_ : Error) (d : Option Response) => d = some .continueWork
  UncaughtException m (some .denied) ∧ ¬ IncorrectControlFlowScoping (m.continuation next permitted) (some .denied)
) :=
open CWE CWE.ExceptionExamples in by
  refine ⟨thrown_uncaught, SpecifiedBehavior.conforming_performances_exclude_violation ?_⟩
  rintro _ trigger d _ ⟨e, same, observed⟩
  exact ⟨e, same, (Option.some.inj observed).symm⟩

theorem case_248_uncaught_without_an_observation_of_the_continuation : (
open CWE CWE.ExceptionExamples in let m := exceptions uncaught
  let next : Option Error → Error → Option (Option Response) := fun _ _ => none
  let permitted := fun (_ : Option Error) (_ : Error) (d : Option Response) => d = some .retry
  UncaughtException m (some .denied) ∧ ¬ IncorrectControlFlowScoping (m.continuation next permitted) (some .denied)
) :=
open CWE CWE.ExceptionExamples in by
  refine ⟨thrown_uncaught, SpecifiedBehavior.absent_performances_exclude_attribution ?_⟩
  rintro _ _ d ⟨e, _, observed⟩
  cases observed

end VulnologyTests.Proofs.ExceptionContinuation__ExceptionHandling
