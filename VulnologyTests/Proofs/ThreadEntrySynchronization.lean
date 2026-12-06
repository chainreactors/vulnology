import Vulnology.CWE.ThreadEntrySynchronization

namespace VulnologyTests.Proofs.ThreadEntrySynchronization

theorem case_572_to_821 : (
open CWE in ∀ {C R S E A : Type} {m : ThreadDispatch C R} {call : C} {p : SynchronizationProtocol S E R A} {i : S}, (m.needsStart call (m.receiver call) → p.inScope (m.receiver call) ∧ p.shared (m.receiver call) ∧ p.requiresCoordination (m.receiver call)) → (m.thread (m.receiver call) → m.called call = .run → ∃ tr s a, TransitionSystem.Runs p.step i tr s ∧ p.used s (m.receiver call) a ∧ p.attempted s (m.receiver call) a ∧ ¬ p.coordinated s (m.receiver call)) → CallsThreadRunInsteadOfStart m call → IncorrectSynchronization p i
) :=
@CWE.ThreadDispatch.incorrect_parent

theorem case_572_private_work : (
open CWE in ∀ {S E A : Type} (p : SynchronizationProtocol S E Unit A) (i : S), (¬ p.shared ()) → CallsThreadRunInsteadOfStart (ThreadDispatch.observed True True .run) () ∧ ¬ IncorrectSynchronization p i
) :=
@CWE.ThreadDispatch.private_work

end VulnologyTests.Proofs.ThreadEntrySynchronization
