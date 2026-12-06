import VulnologyExamples.PrivilegeExecutionExamples
import Vulnology.CWE.ProtectionMechanism
import Vulnology.CWE.PrivilegeExecutionModel

namespace CWE.Protection.GrantFilter

open PrivilegeExecutionExamples

/-- For this boundary the filter is the only mechanism and the returned rights
are the authority in use. Declining the operation exposes no additional right. -/
def model (run : Execute) : Protection Request Unit Unit :=
  single (fun _ => True) (fun _ => True) (fun r =>
    ∀ rights, run r = some rights → ∀ right ∈ rights, right = r.needed)

theorem failure_iff (run : Execute) (r : Request) :
    ProtectionMechanismFailure (model run) r () ↔
      ∃ rights, run r = some rights ∧ ∃ right ∈ rights, right ≠ r.needed := by
  rw [model, single_iff]
  simp [Classical.not_forall]

theorem repaired_adequate (r : Request) : ¬ ProtectionMechanismFailure (model repaired) r () := by
  rw [failure_iff]
  by_cases available : r.needed ∈ r.available <;> simp [repaired, available]

theorem surplus_insufficient (n : Nat) : ProtectionMechanismFailure (model allGrants) ⟨0, [0, 1], n⟩ () :=
  (failure_iff _ _).mpr ⟨[0, 1], rfl, 1, by decide, Nat.one_ne_zero⟩

end CWE.Protection.GrantFilter
