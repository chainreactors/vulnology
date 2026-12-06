import Vulnology.CWE.CWE1109VariablePurposes

namespace VulnologyTests.Proofs.CWE1109VariablePurposes

theorem case_1109_binding_and_element : (
open CWE in ∀ (i : VariablePurposes.Inventory Nat Nat Nat Nat) (el v : Nat), UseOfSameVariableForMultiplePurposes i.model el v ↔ el = i.element ∧ v = i.binding ∧ i.check = true
) :=
open CWE in VariablePurposes.Inventory.at_iff

theorem case_1109_two_tasks : (
open CWE in UseOfSameVariableForMultiplePurposes (⟨3, 4, [5, 6], []⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).model 3 4
) :=
open CWE in (⟨3, 4, [5, 6], []⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).correct.mp (by decide)

theorem case_1109_two_instances : (
open CWE in UseOfSameVariableForMultiplePurposes (⟨3, 4, [], [5, 6]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).model 3 4
) :=
open CWE in (⟨3, 4, [], [5, 6]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).correct.mp (by decide)

theorem case_1109_duplicates : (
open CWE in ¬ UseOfSameVariableForMultiplePurposes (⟨3, 4, [5, 5], [6, 6]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).model 3 4
) :=
open CWE in mt (⟨3, 4, [5, 5], [6, 6]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).correct.mpr (by decide)

theorem case_1109_different_domains : (
open CWE in ¬ UseOfSameVariableForMultiplePurposes (⟨3, 4, [1], [2]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).model 3 4
) :=
open CWE in mt (⟨3, 4, [1], [2]⟩ : VariablePurposes.Inventory Nat Nat Nat Nat).correct.mpr (by decide)

end VulnologyTests.Proofs.CWE1109VariablePurposes
