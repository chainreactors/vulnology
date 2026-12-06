import Vulnology.CWE.SharedStateConsistency

namespace VulnologyTests.Proofs.SharedStateConsistency

theorem case_1250_distinct_replicas_disagree : (
open CWE CWE.SharedState in InconsistentSharedState (pair (fun _ : Unit => True) (fun _ => some 1) (fun _ => some 2)) ()
) :=
open CWE.SharedState in (pair_iff ..).mpr ⟨(), 1, 2, trivial, rfl, rfl, by decide⟩

theorem case_1250_unobserved_replica : (
open CWE CWE.SharedState in ∀ (v : Nat), ¬ InconsistentSharedState (pair (fun _ : Unit => True) (fun _ => some v) (fun _ => none)) ()
) :=
open CWE.SharedState in by intro v bad; obtain ⟨_, _, _, _, _, absent, _⟩ := (pair_iff ..).mp bad; cases absent

theorem case_1250_consistent_replicas : (
open CWE CWE.SharedState in ∀ {S A K V : Type} {c : Comparison S A K V} {s}, (∀ k a b, a ≠ b → c.mustAgree s k a b → c.read s a k = c.read s b k) → ¬ InconsistentSharedState c s
) :=
CWE.SharedState.consistent_reads

end VulnologyTests.Proofs.SharedStateConsistency
