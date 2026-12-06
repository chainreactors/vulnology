import Vulnology.CWE.ResourceLifetime
import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.Synchronization

/-! CWE-662 (Class, Draft): feasible simultaneous accesses violate an
independently required exclusive shared-resource contract. No leaf union. -/
namespace CWE

abbrev ImproperSynchronization (p : SynchronizationProtocol Machine Event Resource Actor)
    (initial : Machine) : Prop := TransitionSystem.Vulnerable p.step p.Safe initial

theorem synchronizationInvariant_excludes_improperSynchronization
    {p : SynchronizationProtocol Machine Event Resource Actor} {initial}
    (start : p.Safe initial)
    (preserves : ∀ s e t, p.step s e t → p.Safe s → p.Safe t) :
    ¬ ImproperSynchronization p initial := TransitionSystem.invariant_excludes_violation start preserves

end CWE
