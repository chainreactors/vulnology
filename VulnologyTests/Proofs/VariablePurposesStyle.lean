import Vulnology.CWE.VariablePurposesStyle

namespace VulnologyTests.Proofs.VariablePurposesStyle

theorem case_1109_approved_source_style : (
open CWE in ∀ a : Conventions.Assessment (VariablePurposes.Inventory Nat Nat Nat Nat) Nat Empty, a.kind = .sourceCode → VariablePurposes.styleRule ∈ a.approved → UseOfSameVariableForMultiplePurposes a.artifact.model a.artifact.element a.artifact.binding → InappropriateSourceCodeStyle a
) :=
open CWE in VariablePurposes.implies_sourceStyle

end VulnologyTests.Proofs.VariablePurposesStyle
