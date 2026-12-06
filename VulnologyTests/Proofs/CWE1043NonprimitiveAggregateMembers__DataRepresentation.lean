import Vulnology.CWE.CWE1043NonprimitiveAggregateMembers
import Vulnology.CWE.DataRepresentation

namespace VulnologyTests.Proofs.CWE1043NonprimitiveAggregateMembers__DataRepresentation

theorem case_1043_to_1093_feasible_layout : (
open CWE in ∀ {F T : Type} [DecidableEq T] (current alternative : AggregateMembers.Inventory F T)
    (available : AggregateMembers.Inventory F T → Prop)
    (preserves : AggregateMembers.Inventory F T → AggregateMembers.Inventory F T → Prop) (limit : Nat),
  current.classifications = alternative.classifications → available alternative → preserves current alternative →
  (∃ n, alternative.count.toOption = some n ∧ n ≤ limit) → AggregateWithExcessiveNonPrimitiveMembers current limit →
  ExcessivelyComplexDataRepresentation (DataRepresentation.measured (fun l => l.used = true)
    (fun l => available l ∧ current.classifications = l.classifications) preserves (fun l => l.count.toOption)) current
) :=
open CWE in fun current alternative available preserves limit classifications feasible same ⟨low, measured, bounded⟩ ⟨isUsed, high, actual, excessive⟩ =>
  ⟨isUsed, alternative, ⟨feasible, classifications⟩, same, low, high, measured, actual, Nat.lt_of_le_of_lt bounded excessive⟩

end VulnologyTests.Proofs.CWE1043NonprimitiveAggregateMembers__DataRepresentation
