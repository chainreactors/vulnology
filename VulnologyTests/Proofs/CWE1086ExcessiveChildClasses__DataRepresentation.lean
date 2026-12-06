import Vulnology.CWE.CWE1086ExcessiveChildClasses
import Vulnology.CWE.DataRepresentation

namespace VulnologyTests.Proofs.CWE1086ExcessiveChildClasses__DataRepresentation

theorem case_1086_to_1093_feasible_layout : (
open CWE in ∀ {C : Type} [DecidableEq C] (cls : C) (used available : DirectInheritance.Hierarchy C → Prop) (preserves : DirectInheritance.Hierarchy C → DirectInheritance.Hierarchy C → Prop)
    (current alternative : DirectInheritance.Hierarchy C) (limit : Nat),
  let metric := (fun h : DirectInheritance.Hierarchy C => (h.directChildren cls).map List.length)
  used current → available alternative → preserves current alternative →
  (∃ n, metric alternative = some n ∧ n ≤ limit) →
  ClassWithExcessiveChildClasses current cls limit → ExcessivelyComplexDataRepresentation (DataRepresentation.measured used available preserves metric) current
) :=
open CWE in fun cls used available preserves current alternative limit isUsed feasible same ⟨low, measured, bounded⟩ ⟨children, actual, excessive⟩ => by
    refine ⟨isUsed, alternative, feasible, same, low, children.length, measured, ?_, Nat.lt_of_le_of_lt bounded excessive⟩
    simp [Option.mem_def] at actual
    simp [actual]

end VulnologyTests.Proofs.CWE1086ExcessiveChildClasses__DataRepresentation
