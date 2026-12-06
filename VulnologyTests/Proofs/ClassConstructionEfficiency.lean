import Vulnology.CWE.ClassConstructionEfficiency

namespace VulnologyTests.Proofs.ClassConstructionEfficiency

theorem case_1063_comparison : (
open CWE CWE.ClassConstruction in ∀ (region : Nat → Nat → Region) (c : CPUComputation Nat Nat) (w a : Nat), c.performed w a → (CreationOfClassInstanceWithinStaticCodeBlock (region w a).model () ∧ InefficientCPUComputation c w a ↔ CreationOfClassInstanceWithinStaticCodeBlock (region w a).model () ∧ ∃ b, c.Improvement w a b)
) :=
open CWE CWE.ClassConstruction in inefficient_static_construction_iff

theorem case_1063_without_1176 : (
open CWE CWE.ClassConstruction in let r : Region := ⟨.staticBlock, [⟨0, 1, .discarded⟩]⟩; CreationOfClassInstanceWithinStaticCodeBlock r.model () ∧ ¬ InefficientCPUComputation (CPUComputation.comparison true true true 1 1) () false
) :=
open CWE CWE.ClassConstruction in static_construction_without_improvement

end VulnologyTests.Proofs.ClassConstructionEfficiency
