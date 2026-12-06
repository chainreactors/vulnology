import Vulnology.Mod.SyntaxBoundaries

namespace VulnologyTests.Proofs.SyntaxBoundaries

theorem boundary_parameter : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization (model raw) [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_changes

theorem boundary_parameter_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 44, 8]
) :=
CWE.parameterDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.parameter_changes

theorem boundary_value : (
open CWE CWE.SyntaxBoundaryExamples in ValueDelimiterNeutralization (model raw) [7, 61, 8]
) :=
CWE.SyntaxBoundaryExamples.value_changes

theorem boundary_value_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 61, 8]
) :=
CWE.valueDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.value_changes

theorem boundary_record : (
open CWE CWE.SyntaxBoundaryExamples in RecordDelimiterNeutralization (model raw) [7, 59, 8]
) :=
CWE.SyntaxBoundaryExamples.record_changes

theorem boundary_record_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 59, 8]
) :=
CWE.recordDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.record_changes

theorem boundary_line : (
open CWE CWE.SyntaxBoundaryExamples in LineDelimiterNeutralization (model raw) [7, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.line_changes

theorem boundary_line_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 10, 8]
) :=
CWE.lineDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.line_changes

theorem boundary_section : (
open CWE CWE.SyntaxBoundaryExamples in SectionDelimiterNeutralization (model raw) [7, 10, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.section_changes

theorem boundary_section_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 10, 10, 8]
) :=
CWE.sectionDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.section_changes

theorem boundary_expression : (
open CWE CWE.SyntaxBoundaryExamples in ExpressionDelimiterNeutralization (model raw) [7, 124, 8]
) :=
CWE.SyntaxBoundaryExamples.expression_changes

theorem boundary_expression_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 124, 8]
) :=
CWE.expressionDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.expression_changes

theorem boundary_terminator : (
open CWE CWE.SyntaxBoundaryExamples in InputTerminatorNeutralization (model raw) [7, 0, 8]
) :=
CWE.SyntaxBoundaryExamples.terminator_changes

theorem boundary_terminator_lifts : (
open CWE CWE.SyntaxBoundaryExamples in ImproperSpecialElementNeutralization (model raw).elements [7, 0, 8]
) :=
CWE.inputTerminatorNeutralization_implies_improperSpecialElementNeutralization CWE.SyntaxBoundaryExamples.terminator_changes

theorem boundary_delimiter_lifts_138 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperSpecialElementNeutralization (model raw).elements [7, 44, 8]
) :=
CWE.improperDelimiterNeutralization_implies_improperSpecialElementNeutralization (CWE.parameterDelimiterNeutralization_implies_improperDelimiterNeutralization CWE.SyntaxBoundaryExamples.parameter_changes)

theorem boundary_line_also_record : (
open CWE CWE.SyntaxBoundaryExamples in RecordDelimiterNeutralization (model raw) [7, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.line_also_record

theorem boundary_section_also_record : (
open CWE CWE.SyntaxBoundaryExamples in RecordDelimiterNeutralization (model raw) [7, 10, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.section_also_record

theorem boundary_termination_discards_suffix : (
open CWE CWE.SyntaxBoundaryExamples in (parse (raw [7, 0, 8, 44, 9])).outcome = some (.ended [7]) ∧ (parse (raw [7, 0, 8, 44, 9])).boundaries = [⟨.terminator, 1, 1⟩]
) :=
CWE.SyntaxBoundaryExamples.termination_discards_suffix

theorem boundary_exact_parameter_tree : (
open CWE CWE.SyntaxBoundaryExamples in (parse (raw [7, 44, 8])).outcome = some (.split .parameter [7] (.data [8]))
) :=
CWE.SyntaxBoundaryExamples.exact_parameter_tree

theorem boundary_quote_first_insufficient : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization (model quoteFirst) [44, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.quote_first_insufficient

theorem boundary_quoted_all : (
open CWE CWE.SyntaxBoundaryExamples in ∀ input role, ¬ (model quoted).Failure role input
) :=
CWE.SyntaxBoundaryExamples.quoted_all_roles_safe

theorem boundary_parameter_not_value : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ValueDelimiterNeutralization (model raw) [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.parameter_is_not_value

theorem boundary_single_line_not_section : (
open CWE CWE.SyntaxBoundaryExamples in ¬ SectionDelimiterNeutralization (model raw) [7, 10, 8]
) :=
CWE.SyntaxBoundaryExamples.single_line_is_not_section

theorem boundary_post_terminator_not_parameter : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ParameterDelimiterNeutralization (model raw) [7, 0, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.post_terminator_is_not_parameter

theorem boundary_ordinary_input_safe : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ImproperSpecialElementNeutralization (elements raw) [7, 8]
) :=
CWE.SyntaxBoundaryExamples.ordinary_input_safe

theorem boundary_missing_origin : (
open CWE CWE.SyntaxBoundaryExamples in ∀ input role, ¬ missingOrigin.Failure role input
) :=
CWE.SyntaxBoundaryExamples.missing_origin_excludes_failure

theorem boundary_zero_length : (
open CWE CWE.SyntaxBoundaryExamples in ∀ role start size, ¬ (BoundaryUse.mk role start 0).Valid size
) :=
CWE.SyntaxBoundaryExamples.zero_length_not_boundary

theorem boundary_outside_output : (
open CWE CWE.SyntaxBoundaryExamples in ∀ role size, ¬ (BoundaryUse.mk role size 1).Valid size
) :=
CWE.SyntaxBoundaryExamples.outside_output_not_boundary

theorem boundary_wrong_source_slice : (
open CWE CWE.SyntaxBoundaryExamples in ¬ (model raw).originates [7, 44, 8] 0 1 (raw [7, 44, 8]) ⟨.parameter, 1, 1⟩
) :=
CWE.SyntaxBoundaryExamples.wrong_source_slice

theorem boundary_permitted_safe : (
open CWE CWE.SyntaxBoundaryExamples in ∀ input role, ¬ permitted.Failure role input
) :=
CWE.SyntaxBoundaryExamples.permitted_boundaries_safe

theorem boundary_wrong_result : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ParameterDelimiterNeutralization wrongResult [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.wrong_result_cannot_bind

theorem boundary_parameter_with_record : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization (model raw) [7, 44, 8, 59, 9]
) :=
CWE.SyntaxBoundaryExamples.parameter_with_record_changes

theorem boundary_intended_parameter_safe : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ParameterDelimiterNeutralization parameterAllowed [7, 44, 8, 59, 9]
) :=
CWE.SyntaxBoundaryExamples.intended_parameter_not_a_failure

theorem boundary_unintended_record : (
open CWE CWE.SyntaxBoundaryExamples in RecordDelimiterNeutralization parameterAllowed [7, 44, 8, 59, 9]
) :=
CWE.SyntaxBoundaryExamples.unintended_record_still_a_failure

theorem boundary_termination_not_delimiting : (
open CWE CWE.SyntaxBoundaryExamples in ¬ ImproperDelimiterNeutralization (model raw) [7, 0, 8]
) :=
CWE.SyntaxBoundaryExamples.termination_is_not_delimiting

theorem boundary_shifted_output_span : (
open CWE CWE.SyntaxBoundaryExamples in ParameterDelimiterNeutralization wrappedModel [7, 44, 8]
) :=
CWE.SyntaxBoundaryExamples.wrapper_shifts_only_output_span

theorem case_141_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, ParameterDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.parameterDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_141 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 61, 8] ∧ ¬ ParameterDelimiterNeutralization (model raw) [7, 61, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨valueDelimiterNeutralization_implies_improperDelimiterNeutralization value_changes, fun h => (by simp : BoundaryRole.parameter ∉ [BoundaryRole.value]) (role_mem_of_failure h)⟩

theorem case_142_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, ValueDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.valueDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_142 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 44, 8] ∧ ¬ ValueDelimiterNeutralization (model raw) [7, 44, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨parameterDelimiterNeutralization_implies_improperDelimiterNeutralization parameter_changes, parameter_is_not_value⟩

theorem case_143_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, RecordDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.recordDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_143 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 44, 8] ∧ ¬ RecordDelimiterNeutralization (model raw) [7, 44, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨parameterDelimiterNeutralization_implies_improperDelimiterNeutralization parameter_changes, fun h => (by simp : BoundaryRole.record ∉ [BoundaryRole.parameter]) (role_mem_of_failure h)⟩

theorem case_144_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, LineDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.lineDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_144 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 44, 8] ∧ ¬ LineDelimiterNeutralization (model raw) [7, 44, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨parameterDelimiterNeutralization_implies_improperDelimiterNeutralization parameter_changes, fun h => (by simp : BoundaryRole.line ∉ [BoundaryRole.parameter]) (role_mem_of_failure h)⟩

theorem case_145_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, SectionDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.sectionDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_145 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 10, 8] ∧ ¬ SectionDelimiterNeutralization (model raw) [7, 10, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨lineDelimiterNeutralization_implies_improperDelimiterNeutralization line_changes, single_line_is_not_section⟩

theorem case_146_to_140 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, ExpressionDelimiterNeutralization m input → ImproperDelimiterNeutralization m input
) :=
CWE.expressionDelimiterNeutralization_implies_improperDelimiterNeutralization

theorem case_140_without_146 : (
open CWE CWE.SyntaxBoundaryExamples in ImproperDelimiterNeutralization (model raw) [7, 44, 8] ∧ ¬ ExpressionDelimiterNeutralization (model raw) [7, 44, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨parameterDelimiterNeutralization_implies_improperDelimiterNeutralization parameter_changes, fun h => (by simp : BoundaryRole.expression ∉ [BoundaryRole.parameter]) (role_mem_of_failure h)⟩

theorem case_140_to_138 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, ImproperDelimiterNeutralization m input → ImproperSpecialElementNeutralization m.elements input
) :=
CWE.improperDelimiterNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_terminates_without_delimiter : (
open CWE CWE.SyntaxBoundaryExamples in ImproperSpecialElementNeutralization (model raw).elements [7, 0, 8] ∧ ¬ ImproperDelimiterNeutralization (model raw) [7, 0, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in by
  refine ⟨inputTerminatorNeutralization_implies_improperSpecialElementNeutralization terminator_changes, ?_⟩
  rintro ⟨role, delimiter, bad⟩
  have occurs := role_mem_of_failure bad
  change role ∈ [BoundaryRole.terminator] at occurs
  obtain rfl := List.mem_singleton.mp occurs
  exact delimiter

theorem case_147_to_138 : (
open CWE in ∀ {I W M T : Type} {m : SyntaxBoundaries I W M T} {input : I}, InputTerminatorNeutralization m input → ImproperSpecialElementNeutralization m.elements input
) :=
CWE.inputTerminatorNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_delimits_without_termination : (
open CWE CWE.SyntaxBoundaryExamples in ImproperSpecialElementNeutralization (model raw).elements [7, 44, 8] ∧ ¬ InputTerminatorNeutralization (model raw) [7, 44, 8]
) :=
open CWE CWE.SyntaxBoundaryExamples in ⟨syntaxBoundaryFailure_implies_improperSpecialElementNeutralization parameter_changes,
  fun h => (by simp : BoundaryRole.terminator ∉ [BoundaryRole.parameter]) (role_mem_of_failure h)⟩

end VulnologyTests.Proofs.SyntaxBoundaries
