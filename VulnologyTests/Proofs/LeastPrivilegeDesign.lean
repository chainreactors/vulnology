import Vulnology.CWE.LeastPrivilegeDesign

namespace VulnologyTests.Proofs.LeastPrivilegeDesign

theorem case_250_least_privilege_design : (
open CWE CWE.SecureDesign CWE.SecureDesign.LeastPrivilege CWE.PrivilegeExecutionExamples in
∀ {run : Execute} {req}, ExecutionWithUnnecessaryPrivileges (execution run) req → underPrinciple (principle run) req
) :=
@CWE.SecureDesign.LeastPrivilege.unnecessary_privileges_violate_design

theorem case_250_surplus_unchanged_risk : (
open CWE CWE.SecureDesign CWE.SecureDesign.LeastPrivilege CWE.PrivilegeExecutionExamples in
underPrinciple (principle allGrants) ⟨0, [0, 2], 0⟩ ∧ ¬ ExecutionWithUnnecessaryPrivileges (execution allGrants) ⟨0, [0, 2], 0⟩
) :=
CWE.SecureDesign.LeastPrivilege.surplus_without_increased_risk

end VulnologyTests.Proofs.LeastPrivilegeDesign
