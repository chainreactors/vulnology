import VulnologyTests.Assert
import Vulnology.Mod.PositionedSpecialElements

namespace VulnologyTests.Rejections.PositionedSpecialElements

-- positioned-leading-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in LeadingSpecialElementNeutralization (model .quoted) [0, 7]
) :=
CWE.PositionedElementExamples.leading_element_changes

-- positioned-multiple-leading-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleLeadingSpecialElementNeutralization (model .quoted) [0, 0, 7]
) :=
CWE.PositionedElementExamples.multiple_leading_elements_change

-- positioned-trailing-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in TrailingSpecialElementNeutralization (model .quoted) [7, 0]
) :=
CWE.PositionedElementExamples.trailing_element_changes

-- positioned-multiple-trailing-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleTrailingSpecialElementNeutralization (model .quoted) [7, 0, 0]
) :=
CWE.PositionedElementExamples.multiple_trailing_elements_change

-- positioned-internal-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in InternalSpecialElementNeutralization (model .quoted) [7, 0, 8]
) :=
CWE.PositionedElementExamples.internal_element_changes

-- positioned-multiple-internal-special-elements-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleInternalSpecialElementNeutralization (model .quoted) [7, 0, 8, 0, 9]
) :=
CWE.PositionedElementExamples.nonconsecutive_internal_elements_change

-- positioned-one-leading-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleLeadingSpecialElementNeutralization (model .raw) [0, 7]
) :=
CWE.PositionedElementExamples.multiple_leading_elements_change

-- positioned-one-trailing-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleTrailingSpecialElementNeutralization (model .raw) [7, 0]
) :=
CWE.PositionedElementExamples.multiple_trailing_elements_change

-- positioned-one-internal-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in MultipleInternalSpecialElementNeutralization (model .raw) [7, 0, 8]
) :=
CWE.PositionedElementExamples.nonconsecutive_internal_elements_change

-- positioned-internal-is-leading-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in LeadingSpecialElementNeutralization (model .raw) [7, 0, 8]
) :=
CWE.PositionedElementExamples.leading_element_changes

-- positioned-internal-is-trailing-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in TrailingSpecialElementNeutralization (model .raw) [7, 0, 8]
) :=
CWE.PositionedElementExamples.trailing_element_changes

-- positioned-missing-trace-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in LeadingSpecialElementNeutralization missingTrace [0, 7]
) :=
CWE.PositionedElementExamples.leading_element_changes

-- positioned-first-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples in ¬ MultipleLeadingSpecialElementNeutralization (model .quoteFirst) [0, 0, 7]
) :=
CWE.PositionedElementExamples.quoted_all_locations_safe [0, 0, 7] (CWE.PositionedElementExamples.model .quoteFirst).Leading 2

-- positioned-duplicate-count-overclaim
expect_proof_error
example : (
([0, 0] : List Nat).Nodup
) :=
by exact (by decide : ([0, 1] : List Nat).Nodup)

end VulnologyTests.Rejections.PositionedSpecialElements
