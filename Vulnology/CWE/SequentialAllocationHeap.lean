import Vulnology.CWE.SequentialAllocation
import Vulnology.CWE.ResourceAllocationRuntime

namespace CWE.SequentialAllocation

open ResourceAllocationRuntime

/-- The typed heap assigns a fresh lifetime and origin event to every successful
allocation. Release updates liveness. Ownership is recorded by the same dispatch. -/
def liveFor (actor : Nat) (state : ResourceAllocationRuntime.State) : Snapshot Nat Nat :=
  (state.heap.resources.filter (fun r => r.live && state.owners.contains (r.lifetime, actor))).map
    (fun r => ⟨r.lifetime, r.origin, r.words.length⟩)

/-- The caller supplies an independent aggregate limit in heap cells. A failed
run retains its existing audit and cannot establish a negative finding. -/
def assess (evaluate : Request → Evaluation) (request : Request) (actor bound : Nat) : Except Failure Bool := do
  let run := evaluate request
  if let some reason := run.error then throw reason
  let _ ← approval request.approvals actor
  return decide (exceeds (liveFor actor run.state) bound)

theorem assess_iff {evaluate : Request → Evaluation} {request : Request} {actor bound : Nat} {policy : Approval}
    (completed : (evaluate request).error = none) (known : approval request.approvals actor = .ok policy) :
    assess evaluate request actor bound = .ok true ↔
      ImproperlyControlledSequentialMemoryAllocation (· = (evaluate request).state) (liveFor actor) bound := by
  rw [at_state]
  simp only [assess, completed, known]
  change (Except.ok (decide _) : Except Failure Bool) = .ok true ↔ _
  simp only [Except.ok.injEq, decide_eq_true_eq]

end CWE.SequentialAllocation
