import Vulnology.Mod.PositionedSpecialElements

namespace VulnologyTests.Proofs.PositionedSpecialElements

theorem positioned_leading_special_elements : (
open CWE CWE.PositionedElementExamples in LeadingSpecialElementNeutralization (model .raw) [0, 7]
) :=
CWE.PositionedElementExamples.leading_element_changes

theorem positioned_leading_lifts_138 : (
open CWE CWE.PositionedElementExamples in ImproperSpecialElementNeutralization (model .raw).elements [0, 7]
) :=
CWE.leadingSpecialElements_imply_improperSpecialElementNeutralization CWE.PositionedElementExamples.leading_element_changes

theorem positioned_multiple_leading_special_elements : (
open CWE CWE.PositionedElementExamples in MultipleLeadingSpecialElementNeutralization (model .raw) [0, 0, 7]
) :=
CWE.PositionedElementExamples.multiple_leading_elements_change

theorem positioned_leading_multiple_lifts : (
open CWE CWE.PositionedElementExamples in LeadingSpecialElementNeutralization (model .raw) [0, 0, 7]
) :=
CWE.multipleLeadingSpecialElements_imply_single CWE.PositionedElementExamples.multiple_leading_elements_change

theorem positioned_trailing_special_elements : (
open CWE CWE.PositionedElementExamples in TrailingSpecialElementNeutralization (model .raw) [7, 0]
) :=
CWE.PositionedElementExamples.trailing_element_changes

theorem positioned_trailing_lifts_138 : (
open CWE CWE.PositionedElementExamples in ImproperSpecialElementNeutralization (model .raw).elements [7, 0]
) :=
CWE.trailingSpecialElements_imply_improperSpecialElementNeutralization CWE.PositionedElementExamples.trailing_element_changes

theorem positioned_multiple_trailing_special_elements : (
open CWE CWE.PositionedElementExamples in MultipleTrailingSpecialElementNeutralization (model .raw) [7, 0, 0]
) :=
CWE.PositionedElementExamples.multiple_trailing_elements_change

theorem positioned_trailing_multiple_lifts : (
open CWE CWE.PositionedElementExamples in TrailingSpecialElementNeutralization (model .raw) [7, 0, 0]
) :=
CWE.multipleTrailingSpecialElements_imply_single CWE.PositionedElementExamples.multiple_trailing_elements_change

theorem positioned_internal_special_elements : (
open CWE CWE.PositionedElementExamples in InternalSpecialElementNeutralization (model .raw) [7, 0, 8]
) :=
CWE.PositionedElementExamples.internal_element_changes

theorem positioned_internal_lifts_138 : (
open CWE CWE.PositionedElementExamples in ImproperSpecialElementNeutralization (model .raw).elements [7, 0, 8]
) :=
CWE.internalSpecialElements_imply_improperSpecialElementNeutralization CWE.PositionedElementExamples.internal_element_changes

theorem positioned_multiple_internal_special_elements : (
open CWE CWE.PositionedElementExamples in MultipleInternalSpecialElementNeutralization (model .raw) [7, 0, 8, 0, 9]
) :=
CWE.PositionedElementExamples.nonconsecutive_internal_elements_change

theorem positioned_internal_multiple_lifts : (
open CWE CWE.PositionedElementExamples in InternalSpecialElementNeutralization (model .raw) [7, 0, 8, 0, 9]
) :=
CWE.multipleInternalSpecialElements_imply_single CWE.PositionedElementExamples.nonconsecutive_internal_elements_change

theorem positioned_first_only_insufficient : (
open CWE CWE.PositionedElementExamples in MultipleLeadingSpecialElementNeutralization (model .quoteFirst) [0, 0, 7]
) :=
CWE.PositionedElementExamples.quoting_first_is_insufficient

theorem positioned_first_origin_neutralized : (
open CWE CWE.PositionedElementExamples in ¬ (model .quoteFirst).unneutralized [0, 0, 7] 0 (render .quoteFirst [0, 0, 7]) (some (CWE.NeutralizationExamples.parse (render .quoteFirst [0, 0, 7])))
) :=
CWE.PositionedElementExamples.first_original_can_be_neutralized

theorem positioned_quoted_all : (
open CWE CWE.PositionedElementExamples in ∀ input location minimum, ¬ (model .quoted).Failure location minimum input
) :=
CWE.PositionedElementExamples.quoted_all_locations_safe

theorem positioned_distinct_occurrences : (
∀ position, ¬ ([position, position] : List Nat).Nodup
) :=
CWE.PositionedElementExamples.duplicate_position_is_not_a_second_occurrence

theorem positioned_internal_not_leading : (
open CWE CWE.PositionedElementExamples in ¬ (model .raw).Leading [7, 0, 8] 1
) :=
CWE.PositionedElementExamples.internal_source_position_is_not_leading

theorem positioned_internal_not_trailing : (
open CWE CWE.PositionedElementExamples in ¬ (model .raw).Trailing [7, 0, 8] 1
) :=
CWE.PositionedElementExamples.internal_source_position_is_not_trailing

theorem positioned_outside_source : (
open CWE CWE.PositionedElementExamples in ¬ (model .raw).unneutralized [0, 7] 2 (CWE.NeutralizationExamples.raw [0, 7]) (some (CWE.NeutralizationExamples.parse (CWE.NeutralizationExamples.raw [0, 7])))
) :=
CWE.PositionedElementExamples.outside_source_has_no_origin

theorem positioned_missing_trace : (
open CWE CWE.PositionedElementExamples in ∀ input location minimum, ¬ missingTrace.Failure location minimum input
) :=
CWE.PositionedElementExamples.missing_trace_cannot_claim_location

theorem case_160_to_138_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : LeadingSpecialElementNeutralization m input),
  ImproperSpecialElementNeutralization m.elements input
) :=
@CWE.leadingSpecialElements_imply_improperSpecialElementNeutralization

theorem case_162_to_138_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : TrailingSpecialElementNeutralization m input),
  ImproperSpecialElementNeutralization m.elements input
) :=
@CWE.trailingSpecialElements_imply_improperSpecialElementNeutralization

theorem case_164_to_138_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : InternalSpecialElementNeutralization m input),
  ImproperSpecialElementNeutralization m.elements input
) :=
@CWE.internalSpecialElements_imply_improperSpecialElementNeutralization

theorem case_161_to_160_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleLeadingSpecialElementNeutralization m input),
  LeadingSpecialElementNeutralization m input
) :=
@CWE.multipleLeadingSpecialElements_imply_single

theorem case_163_to_162_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleTrailingSpecialElementNeutralization m input),
  TrailingSpecialElementNeutralization m input
) :=
@CWE.multipleTrailingSpecialElements_imply_single

theorem case_165_to_164_refinement : (
open CWE in ∀ {Input Wire Meaning Token : Type} {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleInternalSpecialElementNeutralization m input),
  InternalSpecialElementNeutralization m input
) :=
@CWE.multipleInternalSpecialElements_imply_single

end VulnologyTests.Proofs.PositionedSpecialElements
