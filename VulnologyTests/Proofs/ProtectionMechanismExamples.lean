import VulnologyExamples.ProtectionMechanismExamples

namespace VulnologyTests.Proofs.ProtectionMechanismExamples

theorem case_693_missing_class : (
∃ m : CWE.Protection Bool Bool Unit, (∀ c, ¬ m.definedFor c false) ∧ CWE.ProtectionMechanismFailure m true false
) :=
by refine ⟨⟨fun _ _ => True, fun _ _ => False, fun _ _ => False, fun _ _ _ => False⟩, fun _ => id, CWE.Protection.missing trivial (fun _ => id)⟩

theorem case_693_partial_coverage : (
∃ m : CWE.Protection Bool Bool Unit, CWE.ProtectionMechanismFailure m true true ∧ ¬ CWE.ProtectionMechanismFailure m true false
) :=
⟨_, CWE.Protection.partial_defense⟩

theorem case_693_ignored_path : (
∃ m : CWE.Protection Bool Bool Unit, CWE.ProtectionMechanismFailure m false false ∧ ¬ CWE.ProtectionMechanismFailure m true false
) :=
⟨_, CWE.Protection.skipped_path⟩

end VulnologyTests.Proofs.ProtectionMechanismExamples
