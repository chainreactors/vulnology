import Vulnology.CWE.ConstantPlacementStyle

namespace VulnologyTests.Proofs.ConstantPlacementStyle

theorem case_1107_approved_source_style : (
open CWE in ∀ (a : Conventions.Assessment (ConstantPlacement Nat String Nat Nat) Nat Empty) (c i : Nat → Bool), a.kind = .sourceCode → ConstantPlacement.styleRule c i ∈ a.approved → InsufficientIsolationOfSymbolicConstantDefinitions a.artifact c i → InappropriateSourceCodeStyle a
) :=
open CWE in ConstantPlacement.implies_sourceStyle

end VulnologyTests.Proofs.ConstantPlacementStyle
