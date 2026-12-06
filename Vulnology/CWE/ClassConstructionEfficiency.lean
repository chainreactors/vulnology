import Vulnology.CWE.CWE1063StaticBlockConstruction
import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace CWE.ClassConstruction

/-- Fix the region selected by the workload and algorithm. A creation site
provides no cost comparison. The view-1000 parent additionally requires an
executed algorithm and a feasible, suitable improvement for this workload. -/
theorem inefficient_static_construction_iff (region : W → A → Region) (c : CPUComputation W A)
    (w : W) (a : A) (performed : c.performed w a) :
    (CreationOfClassInstanceWithinStaticCodeBlock (region w a).model () ∧ InefficientCPUComputation c w a) ↔
      (CreationOfClassInstanceWithinStaticCodeBlock (region w a).model () ∧ ∃ b, c.Improvement w a b) :=
  and_congr_right' (c.inefficient_iff_of_performed performed)

theorem static_construction_without_improvement :
    let r : Region := ⟨.staticBlock, [⟨0, 1, .discarded⟩]⟩
    CreationOfClassInstanceWithinStaticCodeBlock r.model () ∧
      ¬ InefficientCPUComputation (CPUComputation.comparison true true true 1 1) () false := by
  refine ⟨(region_iff _).mpr ⟨rfl, by decide⟩, ?_⟩
  rw [CPUComputation.comparison_iff]
  simp

end CWE.ClassConstruction
