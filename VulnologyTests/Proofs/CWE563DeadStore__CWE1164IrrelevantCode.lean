import Vulnology.CWE.CWE563DeadStore
import Vulnology.CWE.CWE1164IrrelevantCode

namespace VulnologyTests.Proofs.CWE563DeadStore__CWE1164IrrelevantCode

theorem case_563_to_1164_removal_can_change_observations_only_through_the_assigned_value : (
open CWE in ∀ {Q E S B I V : Type} (flow : StoredValueFlow Q E S B) (removal : CodeRemoval I S V) site binding,
  (flow.assigned site binding → removal.occurs site) →
  (∀ i o, ¬ (removal.original i o ↔ removal.without site i o) → flow.valueUsed site binding) →
  AssignmentWithoutUse flow site binding → IrrelevantCode removal site
) :=
fun _ removal _ _ occurs change dead => removal.irrelevant_of_absent_dependency (occurs dead.1) change dead.2

end VulnologyTests.Proofs.CWE563DeadStore__CWE1164IrrelevantCode
