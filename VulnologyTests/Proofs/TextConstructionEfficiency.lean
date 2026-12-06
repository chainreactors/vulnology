import Vulnology.CWE.TextConstructionEfficiency

namespace VulnologyTests.Proofs.TextConstructionEfficiency

theorem case_1046_1176_executed_comparison : (
open CWE in ∀ (expr : Nat → Nat → TextConstruction) (c : CPUComputation Nat Nat) (w a : Nat), c.performed w a → (CreationOfImmutableTextUsingConcatenation (expr w a) ∧ InefficientCPUComputation c w a ↔ CreationOfImmutableTextUsingConcatenation (expr w a) ∧ ∃ b, c.Improvement w a b)
) :=
open CWE in TextConstruction.inefficient_concat_iff

theorem case_1046_without_1176 : (
open CWE in let c : CPUComputation Unit Unit := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => 1⟩; CreationOfImmutableTextUsingConcatenation ⟨.concatenate, true⟩ ∧ ¬ InefficientCPUComputation c () ()
) :=
open CWE in TextConstruction.concat_without_improvement

end VulnologyTests.Proofs.TextConstructionEfficiency
