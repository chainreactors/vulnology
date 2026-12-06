import VulnologyExamples.PrivilegeExecutionExamples
import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.CWE.PrivilegeExecutionModel

namespace CWE.SecureDesign.LeastPrivilege

open Conventions PrivilegeExecutionExamples

/-- This operation needs exactly the requested right. The implementation
returns the grant list used by the operation, or declines to execute. -/
def surplus (run : Execute) (request : Request) : List Nat :=
  match run request with
  | none => []
  | some rights => rights.filter (· != request.needed)

abbrev principle (run : Execute) := reportedRule "least-privilege" .general (surplus run)

theorem breach_iff (run : Execute) (request : Request) :
    underPrinciple (principle run) request ↔
      ∃ rights, run request = some rights ∧ ∃ right ∈ rights, right ≠ request.needed := by
  rw [reported_iff]
  cases used : run request with
  | none => simp [surplus, used]
  | some rights => simp [surplus, used, List.filter_eq_nil_iff, Classical.not_forall]

theorem unnecessary_privileges_violate_design {run request}
    (wrong : ExecutionWithUnnecessaryPrivileges (execution run) request) :
    underPrinciple (principle run) request := by
  obtain ⟨_, _, minimum, sufficient, ⟨_, right, ⟨rights, used, present⟩, extra⟩, _⟩ := wrong
  apply (breach_iff _ _).mpr
  exact ⟨rights, used, right, present, fun equal => extra (equal ▸ sufficient.1)⟩

theorem repaired_observes_least_privilege (request) : ¬ underPrinciple (principle repaired) request := by
  rw [reported_iff]
  by_cases available : request.needed ∈ request.available <;> simp [surplus, repaired, available]

theorem surplus_without_increased_risk :
    underPrinciple (principle allGrants) ⟨0, [0, 2], 0⟩ ∧
      ¬ ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 2], 0⟩ := by
  constructor
  · exact (breach_iff _ _).mpr ⟨[0, 2], rfl, 2, by decide, by decide⟩
  · rintro ⟨_, _, _, _, _, _, increased⟩
    simp [execution, allGrants] at increased

end CWE.SecureDesign.LeastPrivilege
