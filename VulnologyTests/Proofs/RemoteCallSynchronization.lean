import Vulnology.CWE.RemoteCallSynchronization

namespace VulnologyTests.Proofs.RemoteCallSynchronization

theorem case_1088_to_821_shared_schedule : (
open CWE in ∀ {I R M E A : Type} {m : RemoteAccess I R} {i : I} {p : SynchronizationProtocol M E R A} {initial : M}, (∀ r, m.calls i r → m.remote i r → p.inScope r ∧ p.shared r ∧ p.requiresCoordination r) → (∀ r, m.calls i r → m.synchronous i → ∃ trace final actor, TransitionSystem.Runs p.step initial trace final ∧ p.used final r actor ∧ p.attempted final r actor) → (∀ r limit, m.calls i r → m.effective i r limit → limit.unbounded → ¬ p.AllSchedulesCoordinated initial r) → SynchronousAccessWithoutTimeout m i → IncorrectSynchronization p initial
) :=
@CWE.RemoteAccess.to_synchronization

theorem case_1088_private_remote_resource : (
open CWE in ∀ {M E A : Type} (p : SynchronizationProtocol M E Unit A) (initial : M), (¬ p.shared ()) → SynchronousAccessWithoutTimeout (RemoteAccess.observed True True .absent) () ∧ ¬ IncorrectSynchronization p initial
) :=
@CWE.RemoteAccess.private_remote

end VulnologyTests.Proofs.RemoteCallSynchronization
