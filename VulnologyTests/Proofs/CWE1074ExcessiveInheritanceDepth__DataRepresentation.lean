import Vulnology.CWE.CWE1074ExcessiveInheritanceDepth
import Vulnology.CWE.DataRepresentation

namespace VulnologyTests.Proofs.CWE1074ExcessiveInheritanceDepth__DataRepresentation

theorem case_1074_to_1093_feasible_layout : (
open CWE in ∀ {C : Type} [DecidableEq C] (cls : C) (used available : DirectInheritance.Hierarchy C → Prop) (preserves : DirectInheritance.Hierarchy C → DirectInheritance.Hierarchy C → Prop)
    (current alternative : DirectInheritance.Hierarchy C) (limit : Nat),
  let metric := (fun h : DirectInheritance.Hierarchy C => (h.depth cls).toOption)
  used current → available alternative → preserves current alternative →
  (∃ n, metric alternative = some n ∧ n ≤ limit) →
  ClassWithExcessiveInheritanceDepth current cls limit → ExcessivelyComplexDataRepresentation (DataRepresentation.measured used available preserves metric) current
) :=
open CWE in fun cls used available preserves current alternative limit isUsed feasible same ⟨low, measured, bounded⟩ ⟨high, counted, excessive⟩ =>
    ⟨isUsed, alternative, feasible, same, low, high, measured, counted, Nat.lt_of_le_of_lt bounded excessive⟩

end VulnologyTests.Proofs.CWE1074ExcessiveInheritanceDepth__DataRepresentation
