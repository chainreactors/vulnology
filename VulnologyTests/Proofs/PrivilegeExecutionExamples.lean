import VulnologyExamples.PrivilegeExecutionExamples

namespace VulnologyTests.Proofs.PrivilegeExecutionExamples

theorem privilege_execution_minimum : (
open CWE CWE.PrivilegeExecutionExamples in ∀ run request, (execution run).MinimalSufficient request (fun privilege => privilege = request.needed)
) :=
CWE.PrivilegeExecutionExamples.singleton_minimum

theorem privilege_execution_repaired : (
open CWE CWE.PrivilegeExecutionExamples in ∀ request, ¬ ExecutionWithUnnecessaryPrivileges (execution repaired) request
) :=
CWE.PrivilegeExecutionExamples.repaired_excludes_unnecessary

theorem privilege_execution_unavailable : (
open CWE CWE.PrivilegeExecutionExamples in ∀ request, ¬ request.needed ∈ request.available → ¬ (execution repaired).executed request
) :=
CWE.PrivilegeExecutionExamples.unavailable_not_executed

theorem privilege_execution_no_created_grants : (
open CWE CWE.PrivilegeExecutionExamples in ∀ request rights, repaired request = some rights → ∀ privilege, privilege ∈ rights → privilege ∈ request.available
) :=
CWE.PrivilegeExecutionExamples.repaired_never_creates_privileges

theorem privilege_execution_risk_increases : (
open CWE CWE.PrivilegeExecutionExamples in ∀ baseline, ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], baseline⟩
) :=
CWE.PrivilegeExecutionExamples.excess_increases_risk

theorem privilege_execution_new_weakness : (
open CWE CWE.PrivilegeExecutionExamples in ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], 0⟩
) :=
CWE.PrivilegeExecutionExamples.new_weakness

theorem privilege_execution_amplification : (
open CWE CWE.PrivilegeExecutionExamples in ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 1], 5⟩
) :=
CWE.PrivilegeExecutionExamples.amplifies_existing_weakness

theorem privilege_execution_excess_no_impact : (
open CWE CWE.PrivilegeExecutionExamples in ∀ request, ¬ ExecutionWithUnnecessaryPrivileges { execution allGrants with risk := fun _ _ (_ : Unit) => 0 } request
) :=
CWE.PrivilegeExecutionExamples.excess_without_risk_not_250

theorem privilege_execution_none : (
open CWE CWE.PrivilegeExecutionExamples in ∀ request, ¬ ExecutionWithUnnecessaryPrivileges (execution (fun _ => none)) request
) :=
CWE.PrivilegeExecutionExamples.no_execution_no_250

theorem privilege_execution_duplicates_minimal : (
open CWE CWE.PrivilegeExecutionExamples in ¬ ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 0], 0⟩
) :=
CWE.PrivilegeExecutionExamples.duplicate_grants_minimal

theorem privilege_execution_alternative_minima : (
open CWE CWE.PrivilegeExecutionExamples in (show PrivilegeExecution Unit Nat Unit from { inScope := fun _ => True, executed := fun _ => True, actual := fun _ privilege => privilege = 1, sufficient := fun _ rights => rights 0 ∨ rights 1, risk := fun _ _ _ => 0 }).MinimalSufficient () (fun privilege => privilege = 1)
) :=
CWE.PrivilegeExecutionExamples.incomparable_minima_allowed

end VulnologyTests.Proofs.PrivilegeExecutionExamples
