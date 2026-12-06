import VulnologyTests.Assert
import Vulnology.Mod.SyntaxBoundaries

namespace VulnologyTests.Rejections.SyntaxBoundaries

-- boundary-parameter-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization (model quoted) [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-value-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ValueDelimiterNeutralization (model quoted) [7, 61, 8]
) :=
CWE.SyntaxBoundaryExamples.value_changes

-- boundary-record-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in RecordDelimiterNeutralization (model quoted) [7, 59, 8]
) :=
CWE.SyntaxBoundaryExamples.record_changes

-- boundary-line-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in LineDelimiterNeutralization (model quoted) [7, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.line_changes

-- boundary-section-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in SectionDelimiterNeutralization (model quoted) [7, 10, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.section_changes

-- boundary-expression-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ExpressionDelimiterNeutralization (model quoted) [7, 124, 8]
) :=
CWE.SyntaxBoundaryExamples.expression_changes

-- boundary-terminator-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in InputTerminatorNeutralization (model quoted) [7, 0, 8]
) :=
CWE.SyntaxBoundaryExamples.terminator_changes

-- boundary-role-substitution-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ValueDelimiterNeutralization (model raw) [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-single-line-is-section-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in SectionDelimiterNeutralization (model raw) [7, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.section_changes

-- boundary-post-terminator-parameter-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization (model raw) [7, 0, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-missing-origin-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization missingOrigin [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-wrong-result-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization wrongResult [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-permitted-failure-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization permitted [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

-- boundary-first-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ParameterDelimiterNeutralization (model quoteFirst) [44, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.quoted_all_roles_safe [44, 44, 8] .parameter

-- boundary-zero-length-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in (BoundaryUse.mk .parameter 1 0).Valid 3
) :=
by exact (by decide : 0 < (1 : Nat) ∧ 1 + 1 ≤ 3)

-- boundary-wrong-source-slice-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in (model raw).originates [7, 44, 8] 0 1 (raw [7, 44, 8]) ⟨.parameter, 1, 1⟩
) :=
by exact (show (CWE.SyntaxBoundaryExamples.model CWE.SyntaxBoundaryExamples.raw).originates [7, 44, 8] 1 1 (CWE.SyntaxBoundaryExamples.raw [7, 44, 8]) ⟨.parameter, 1, 1⟩ from ⟨rfl, rfl, rfl, rfl⟩)

-- boundary-intended-parameter-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization parameterAllowed [7, 44, 8, 59, 9]
) :=
CWE.SyntaxBoundaryExamples.parameter_with_record_changes

-- boundary-terminator-delimiter-overclaim
expect_proof_error
example : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 0, 8]
) :=
CWE.parameterDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.parameter_changes

end VulnologyTests.Rejections.SyntaxBoundaries
