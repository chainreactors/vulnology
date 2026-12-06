import Vulnology.CWE.SequentialAllocation

namespace VulnologyTests.Proofs.SequentialAllocation

theorem case_1325_bounded_pieces : (
open CWE CWE.SequentialAllocation in exceeds ([⟨1, 11, 2⟩, ⟨2, 12, 2⟩] : Snapshot Nat Nat) 3
) :=
by decide

theorem case_1325_one_backing_store : (
open CWE CWE.SequentialAllocation in ¬ exceeds ([⟨1, 11, 2⟩, ⟨2, 11, 2⟩] : Snapshot Nat Nat) 3
) :=
by decide

theorem case_1325_one_object : (
open CWE CWE.SequentialAllocation in ¬ exceeds ([⟨1, 11, 2⟩, ⟨1, 12, 2⟩] : Snapshot Nat Nat) 3
) :=
by decide

theorem case_1325_one_allocation : (
open CWE CWE.SequentialAllocation in ¬ exceeds ([⟨1, 11, 4⟩] : Snapshot Nat Nat) 3
) :=
by decide

theorem case_1325_bounded : (
open CWE CWE.SequentialAllocation in ∀ {S O A : Type} {f : S → Prop} {live : S → Snapshot O A} {n : Nat}, (∀ s, f s → total (live s) ≤ n) → ¬ ImproperlyControlledSequentialMemoryAllocation f live n
) :=
fun limit => CWE.SequentialAllocation.bounded limit

theorem case_1325_snapshot : (
open CWE CWE.SequentialAllocation in ∀ {S O A : Type} (live : S → Snapshot O A) (s : S) (n : Nat), ImproperlyControlledSequentialMemoryAllocation (· = s) live n ↔ exceeds (live s) n
) :=
CWE.SequentialAllocation.at_state

theorem case_1325_to_770 : (
open CWE CWE.SequentialAllocation in ∀ {S E R Actor Site D V O A : Type} {p : AllocationRestriction S E R Actor Site D V} {live : S → Snapshot O A} {before after : S} {e : E} {r : R} {a : Actor} {s : Site} {d : D} {n : Nat} {h : List E} {c : V},
  exceeds (live after) n → TransitionSystem.Runs p.control.protocol.step p.control.initial h before →
  p.control.protocol.step before e after → p.control.allocation before e after r →
  p.allocatesFor before e after r a s → p.control.limited r → p.reusable r → p.control.protocol.inScope after r →
  p.required s a r d n → p.supported s a r d c → p.permits before e after d c →
  p.quantity c d = total (live after) → AllocationWithoutIntendedLimits p
) :=
fun bad prior step alloc own lim reuse scope req supp permit qty => CWE.SequentialAllocation.to_allocation_limit bad prior step alloc own lim reuse scope req supp permit qty

theorem case_1325_independent_parent : (
open CWE CWE.SequentialAllocation in ∀ {S E R Actor Site D V O A : Type} {p : AllocationRestriction S E R Actor Site D V} {live : Snapshot O A} {n : Nat}, exceeds live n → (∀ s a r d k, ¬ p.required s a r d k) → exceeds live n ∧ ¬ AllocationWithoutIntendedLimits p
) :=
fun bad absent => CWE.SequentialAllocation.independent_limit bad absent

end VulnologyTests.Proofs.SequentialAllocation
