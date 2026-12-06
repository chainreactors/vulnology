import Vulnology.CWE.GuardedAllocation

namespace VulnologyTests.Proofs.GuardedAllocation

theorem case_121_source_frame_criterion : (
open CWE CWE.GuardedAllocation in ∀ (p : Program) (q : Request), StackBufferOverflow p.buffers q ↔ p.stackCriterion q
) :=
CWE.GuardedAllocation.Program.stack_iff

theorem case_122_source_heap_criterion : (
open CWE CWE.GuardedAllocation in ∀ (p : Program) (q : Request), HeapBufferOverflow p.buffers q ↔ p.heapCriterion q
) :=
CWE.GuardedAllocation.Program.heap_iff

theorem case_680_source_causal_criterion : (
open CWE CWE.GuardedAllocation in ∀ (p : Program) (required : Formula) (q : Request), IntegerOverflowToBufferOverflow (p.chain required) q ↔ p.chainCriterion required q
) :=
CWE.GuardedAllocation.Program.chain_iff

theorem case_680_source_reachable_calculation : (
open CWE CWE.GuardedAllocation in ∀ (p : Program) {q : Request}, p.reached q → p.evaluated q = (p.size.size q : Int)
) :=
CWE.GuardedAllocation.Program.exact_on_path

theorem allocation_source_different_activation : (
open CWE CWE.GuardedAllocation in ∀ (p : Program) {a b : Request} {site i}, a.activation ≠ b.activation → ¬ p.buffers.access.writes a ⟨b,site⟩ i
) :=
CWE.GuardedAllocation.Program.other_lifetime

end VulnologyTests.Proofs.GuardedAllocation
