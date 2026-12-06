import Vulnology.CWE.ThreadSharedData

namespace VulnologyTests.Proofs.ThreadSharedData

theorem case_567_distinct_thread_peers : (
open CWE in open ThreadSharedData in ∀ {S E R A : Type} {d : ThreadSharedData R A} {p : SynchronizationProtocol S E R A} {i : S}, (∀ r a b, d.datum r → d.peers r a b → a = b) → ¬ UnsynchronizedAccessToSharedData d p i
) :=
@CWE.ThreadSharedData.no_thread_peer

theorem case_567_properly_coordinated : (
open CWE in open ThreadSharedData in ∀ {S E R A : Type} {d : ThreadSharedData R A} {p : SynchronizationProtocol S E R A} {i : S}, (¬ MissingSynchronization p i) → (¬ IncorrectSynchronization p i) → ¬ UnsynchronizedAccessToSharedData d p i
) :=
@CWE.ThreadSharedData.excluded_by_protocol

theorem case_567_to_820 : (
open CWE in open ThreadSharedData in ∀ {S E R A : Type} {d : ThreadSharedData R A} {p : SynchronizationProtocol S E R A} {i : S}, UnsynchronizedAccessToSharedData d p i → (∀ tr s, TransitionSystem.Runs p.step i tr s → ∀ r a b, d.Access p s r a b → p.attempted s r a → p.coordinated s r) → MissingSynchronization p i
) :=
@CWE.ThreadSharedData.missing_parent

theorem case_567_to_662 : (
open CWE in open ThreadSharedData in ∀ {S E R A : Type} {d : ThreadSharedData R A} {p : SynchronizationProtocol S E R A} {i : S}, UnsynchronizedAccessToSharedData d p i → (∀ tr s, TransitionSystem.Runs p.step i tr s → ∀ r a b, d.Access p s r a b → Unprotected p s r a → p.requiresExclusive r ∧ p.overlaps s r a b) → ImproperSynchronization p i
) :=
@CWE.ThreadSharedData.exclusive_parent

end VulnologyTests.Proofs.ThreadSharedData
