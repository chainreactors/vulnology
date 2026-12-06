import Vulnology.CWE.CWE1055MultipleConcreteBases
import Vulnology.CWE.DataRepresentation

namespace VulnologyTests.Proofs.CWE1055MultipleConcreteBases__DataRepresentation

theorem case_1055_to_1093_feasible_layout : (
open CWE in ∀ {C : Type} [DecidableEq C] (current : DirectInheritance.ClassifiedHierarchy C)
    (alternative : DirectInheritance.Hierarchy C) (cls : C) (used available : DirectInheritance.Hierarchy C → Prop)
    (preserves : DirectInheritance.Hierarchy C → DirectInheritance.Hierarchy C → Prop),
  used current.hierarchy → available alternative → preserves current.hierarchy alternative →
  (∃ parents, alternative.directParents cls = some parents ∧ parents.length ≤ 1) →
  MultipleInheritanceFromConcreteClasses current cls →
  ExcessivelyComplexDataRepresentation (DataRepresentation.measured used available preserves
    (fun h => (h.directParents cls).map List.length)) current.hierarchy
) :=
open CWE in fun current alternative cls used available preserves inUse feasible same ⟨parents, alternativeCount, small⟩
    ⟨bases, actual, first, firstMem, second, secondMem, distinct, _, _⟩ => by
  have multiple : 1 < bases.length := by
    cases bases with
    | nil => simp at firstMem
    | cons hd rest =>
      cases rest with
      | nil => simp_all
      | cons _ _ => simp
  simp [Option.mem_def] at actual
  exact ⟨inUse, alternative, feasible, same, parents.length, bases.length, by simp [alternativeCount],
    by simp [actual], Nat.lt_of_le_of_lt small multiple⟩

end VulnologyTests.Proofs.CWE1055MultipleConcreteBases__DataRepresentation
