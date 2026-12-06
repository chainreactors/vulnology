import Vulnology.CWE.StorageMethodSet

namespace VulnologyTests.Proofs.StorageMethodSet

theorem storage_method_set_meaning : (
open CWE.StorageMethods in ∀ (q : Rule) e, q.test e = true ↔ q.meaning e
) :=
CWE.StorageMethods.Rule.correct

theorem storage_method_set_partial : (
open CWE.StorageMethods in ∃ e, ¬ Rule.serialization.meaning e ∧ Rule.comparison.meaning e
) :=
CWE.StorageMethods.partial_method_set

end VulnologyTests.Proofs.StorageMethodSet
