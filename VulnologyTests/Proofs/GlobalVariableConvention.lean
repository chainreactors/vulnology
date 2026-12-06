import Vulnology.CWE.GlobalVariableConvention

namespace VulnologyTests.Proofs.GlobalVariableConvention

theorem case_1108_approved_global_convention : (
open CWE CWE.GlobalReliance in ∀ {B P R C : Type} (a : Conventions.Assessment (Model B P R C) P Empty) (measure : List (Access B P R) → Nat) (maximum : Nat), convention measure maximum ∈ a.approved → ExcessiveRelianceOnGlobalVariables a.artifact measure maximum → InsufficientAdherenceToConventions a
) :=
by intro B P R C a measure maximum approved finding; exact CWE.GlobalReliance.approved_convention a measure maximum approved finding

theorem case_1108_without_global_convention : (
open CWE CWE.GlobalReliance in ∃ m : Model Unit Nat Unit Unit, ExcessiveRelianceOnGlobalVariables m List.length 1 ∧ ¬ InsufficientAdherenceToConventions (⟨m, .sourceCode, []⟩ : Conventions.Assessment _ Nat Empty)
) :=
by
  let m : CWE.GlobalReliance.Model Unit Nat Unit Unit := ⟨[⟨(), 0, (), .read⟩, ⟨(), 1, (), .write⟩], fun _ => [()]⟩
  exact ⟨m, CWE.GlobalReliance.unapproved_boundary m List.length 1 (by decide)⟩

end VulnologyTests.Proofs.GlobalVariableConvention
