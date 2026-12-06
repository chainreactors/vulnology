import Vulnology.CWE.RaceCWE362

namespace VulnologyTests.Proofs.RaceCWE362

theorem case_362_to_662_refinement : (
open CWE in ∀ {Machine Event Resource Actor : Type}
  {p : RaceWindow Machine Event Resource Actor} {initial : Machine},
  (∀ (before : Machine) (event : Event) (after : Machine) (resource : Resource) (owner modifier : Actor),
      p.concurrent before event after resource owner modifier →
        p.synchronization.overlaps before resource owner modifier) →
    ConcurrentExecutionRace p initial → ImproperSynchronization p.synchronization initial
) :=
@CWE.concurrentRace_implies_improperSynchronization

end VulnologyTests.Proofs.RaceCWE362
