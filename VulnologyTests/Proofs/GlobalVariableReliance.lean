import Vulnology.CWE.GlobalVariableReliance

namespace VulnologyTests.Proofs.GlobalVariableReliance

theorem case_1108_no_feasible_local_context : (
open CWE CWE.GlobalReliance in ∀ {B P R C : Type} (m : Model B P R C) (measure : List (Access B P R) → Nat) (maximum : Nat), (∀ a ∈ m.accesses, m.alternatives a.binding = []) → ¬ ExcessiveRelianceOnGlobalVariables m measure maximum
) :=
by intro B P R C m measure maximum needed; exact CWE.GlobalReliance.no_narrower_context m measure maximum needed

theorem case_1108_equality_with_limit : (
open CWE CWE.GlobalReliance in ∀ {B P R C : Type} (m : Model B P R C) (measure : List (Access B P R) → Nat), ¬ ExcessiveRelianceOnGlobalVariables m measure (measure m.avoidable)
) :=
by intro B P R C m measure; exact CWE.GlobalReliance.at_limit m measure

end VulnologyTests.Proofs.GlobalVariableReliance
