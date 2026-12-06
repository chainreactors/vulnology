import Vulnology.CWE.ConstantPlacementRelations

namespace VulnologyTests.Proofs.ConstantPlacementRelations

theorem case_1106_1107_single_use : (
open CWE in ∀ (p : ConstantPlacement Nat String Nat Nat) (c i : Nat → Bool) (change : Nat → Prop), InsufficientIsolationOfSymbolicConstantDefinitions p c i → ¬ InsufficientUseOfSymbolicConstants [p.use] change
) :=
open CWE in ConstantPlacement.misplaced_excludes_missing_symbol

theorem case_1106_1107_distinct_uses : (
open CWE in ∃ (p : ConstantPlacement Nat String Nat Nat) (other : LiteralConstants.Use Nat String Nat), p.use.site ≠ other.site ∧ p.use.value = other.value ∧ InsufficientIsolationOfSymbolicConstantDefinitions p (fun _ => false) (fun _ => false) ∧ InsufficientUseOfSymbolicConstants [p.use, other] (fun site => site = 1)
) :=
open CWE in ConstantPlacement.distinct_uses_can_have_both

end VulnologyTests.Proofs.ConstantPlacementRelations
