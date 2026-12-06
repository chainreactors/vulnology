import VulnologyExamples.NeutralizationExamples

namespace VulnologyTests.Proofs.NeutralizationExamples

theorem quoted_interpretation : (
∀ input, CWE.NeutralizationExamples.parse (CWE.NeutralizationExamples.quoted input) = [input]
) :=
CWE.NeutralizationExamples.quoted_preserves_interpretation

theorem neutralization_pillar : (
CWE.ImproperNeutralization (CWE.NeutralizationExamples.flow CWE.NeutralizationExamples.raw) [7,0,8]
) :=
CWE.NeutralizationExamples.unquoted_output_violates_boundary

theorem special_element_control : (
CWE.ImproperSpecialElementNeutralization (CWE.NeutralizationExamples.elements CWE.NeutralizationExamples.raw) [7,0,8]
) :=
CWE.NeutralizationExamples.unquoted_separator_changes_interpretation

theorem downstream_output_injection : (
CWE.DownstreamInjection (CWE.NeutralizationExamples.elements CWE.NeutralizationExamples.raw) [7,0,8]
) :=
CWE.NeutralizationExamples.constructed_output_injection

theorem output_structure_failure : (
CWE.ImproperOutputEncoding (CWE.NeutralizationExamples.encoding CWE.NeutralizationExamples.raw) [7,0,8]
) :=
CWE.NeutralizationExamples.output_structure_changed

theorem neutralization_fixed : (
∀ input, ¬ CWE.ImproperNeutralization (CWE.NeutralizationExamples.flow CWE.NeutralizationExamples.quoted) input
) :=
CWE.NeutralizationExamples.quoted_excludes_neutralization

theorem special_elements_fixed : (
∀ input, ¬ CWE.ImproperSpecialElementNeutralization (CWE.NeutralizationExamples.elements CWE.NeutralizationExamples.quoted) input
) :=
CWE.NeutralizationExamples.quoted_excludes_special_elements

theorem output_injection_fixed : (
∀ input, ¬ CWE.DownstreamInjection (CWE.NeutralizationExamples.elements CWE.NeutralizationExamples.quoted) input
) :=
CWE.NeutralizationExamples.quoted_excludes_injection

theorem custom_command_context : (
open CWE CWE.NeutralizationExamples in CommandInjection (command (.other "custom protocol")) [7,0,8] ∧ ¬ OSCommandInjection (command (.other "custom protocol")) [7,0,8]
) :=
CWE.NeutralizationExamples.custom_command_is_not_os_injection

theorem os_command_context : (
open CWE CWE.NeutralizationExamples in OSCommandInjection (command .operatingSystem) [7,0,8]
) :=
CWE.NeutralizationExamples.os_command_context

theorem non_sql_query_context : (
open CWE CWE.NeutralizationExamples in QueryInjection (query (.other "LDAP")) [7,0,8] ∧ ¬ SQLInjection (query (.other "LDAP")) [7,0,8]
) :=
CWE.NeutralizationExamples.non_sql_query_is_not_sql_injection

theorem sql_query_context : (
open CWE CWE.NeutralizationExamples in SQLInjection (query .sql) [7,0,8]
) :=
CWE.NeutralizationExamples.sql_query_context

theorem generated_code_context : (
open CWE CWE.NeutralizationExamples in CodeInjection (code .generated) [7,0,8]
) :=
CWE.NeutralizationExamples.code_generation_context

theorem dynamic_code_context : (
open CWE CWE.NeutralizationExamples in DynamicCodeInjection (code .dynamicEvaluation) [7,0,8]
) :=
CWE.NeutralizationExamples.dynamic_code_context

theorem saved_code_context : (
open CWE CWE.NeutralizationExamples in SavedCodeInjection (code .savedExecutable) [7,0,8]
) :=
CWE.NeutralizationExamples.saved_code_context

theorem generated_not_dynamic : (
open CWE CWE.NeutralizationExamples in ¬ DynamicCodeInjection (code .generated) [7,0,8]
) :=
CWE.NeutralizationExamples.generated_is_not_dynamic

theorem dynamic_not_saved : (
open CWE CWE.NeutralizationExamples in ¬ SavedCodeInjection (code .dynamicEvaluation) [7,0,8]
) :=
CWE.NeutralizationExamples.dynamic_is_not_saved

theorem malformed_boundary : (
CWE.ImproperNeutralization CWE.NeutralizationExamples.malformed ()
) :=
CWE.NeutralizationExamples.malformed_boundary

theorem injection_not_encoding : (
open CWE CWE.NeutralizationExamples in DownstreamInjection (elements raw) [7,0,8] ∧ ¬ ImproperOutputEncoding sameStructure [7,0,8]
) :=
CWE.NeutralizationExamples.injection_without_structure_failure

theorem command_allowed_by_policy : (
open CWE CWE.NeutralizationExamples in ¬ DownstreamInjection { elements raw with intended := fun _ _ => True } [7,0,8]
) :=
CWE.NeutralizationExamples.controlled_commands_allowed_by_policy

theorem output_encoding_fixed : (
∀ input, ¬ CWE.ImproperOutputEncoding (CWE.NeutralizationExamples.encoding CWE.NeutralizationExamples.quoted) input
) :=
CWE.NeutralizationExamples.quoted_excludes_encoding_failure

theorem command_label_without_sink : (
open CWE CWE.NeutralizationExamples in DownstreamInjection commandLabelOnly.elements [7,0,8] ∧ ¬ OSCommandInjection commandLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.command_label_without_sink

theorem query_label_without_sink : (
open CWE CWE.NeutralizationExamples in DownstreamInjection queryLabelOnly.elements [7,0,8] ∧ ¬ SQLInjection queryLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.query_label_without_sink

theorem code_label_without_sink : (
open CWE CWE.NeutralizationExamples in DownstreamInjection codeLabelOnly.elements [7,0,8] ∧ ¬ DynamicCodeInjection codeLabelOnly [7,0,8]
) :=
CWE.NeutralizationExamples.code_label_without_sink

theorem query_other_wire : (
open CWE CWE.NeutralizationExamples in ¬ SQLInjection queryOnOtherWire [7,0,8]
) :=
CWE.NeutralizationExamples.unrelated_query_is_not_a_binding

theorem case_89_to_943 : (
open CWE in ∀ {I W M : Type} {q : QueryFlow I W M} {i : I}, SQLInjection q i → QueryInjection q i
) :=
CWE.sqlInjection_implies_queryInjection

theorem case_78_to_77 : (
open CWE in ∀ {I W M : Type} {c : CommandFlow I W M} {i : I}, OSCommandInjection c i → CommandInjection c i
) :=
CWE.osCommandInjection_implies_commandInjection

theorem case_943_to_74 : (
open CWE in ∀ {I W M : Type} {q : QueryFlow I W M} {i : I}, QueryInjection q i → DownstreamInjection q.elements i
) :=
fun h => CWE.injectionInContext_implies_downstreamInjection h

theorem case_943_missing_interpreter : (
open CWE CWE.NeutralizationExamples in DownstreamInjection queryLabelOnly.elements [7,0,8] ∧ ¬ QueryInjection queryLabelOnly [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨query_label_without_sink.1, fun h => query_label_without_sink.2 ⟨h, rfl⟩⟩

theorem case_77_to_74 : (
open CWE in ∀ {I W M : Type} {c : CommandFlow I W M} {i : I}, CommandInjection c i → DownstreamInjection c.elements i
) :=
fun h => CWE.injectionInContext_implies_downstreamInjection h

theorem case_77_missing_interpreter : (
open CWE CWE.NeutralizationExamples in DownstreamInjection commandLabelOnly.elements [7,0,8] ∧ ¬ CommandInjection commandLabelOnly [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨command_label_without_sink.1, fun h => command_label_without_sink.2 ⟨h, rfl⟩⟩

theorem case_94_to_74 : (
open CWE in ∀ {I W M : Type} {c : CodeFlow I W M} {i : I}, CodeInjection c i → DownstreamInjection c.elements i
) :=
fun h => CWE.injectionInContext_implies_downstreamInjection h

theorem case_94_missing_interpreter : (
open CWE CWE.NeutralizationExamples in DownstreamInjection codeLabelOnly.elements [7,0,8] ∧ ¬ CodeInjection codeLabelOnly [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨code_label_without_sink.1, fun h => code_label_without_sink.2 ⟨h, rfl⟩⟩

theorem case_89_to_74 : (
open CWE in ∀ {I W M : Type} {q : QueryFlow I W M} {i : I}, SQLInjection q i → DownstreamInjection q.elements i
) :=
fun h => CWE.injectionInContext_implies_downstreamInjection (CWE.sqlInjection_implies_queryInjection h)

theorem case_78_to_74 : (
open CWE in ∀ {I W M : Type} {c : CommandFlow I W M} {i : I}, OSCommandInjection c i → DownstreamInjection c.elements i
) :=
fun h => CWE.injectionInContext_implies_downstreamInjection (CWE.osCommandInjection_implies_commandInjection h)

theorem case_95_to_94 : (
open CWE in ∀ {I W M : Type} {c : CodeFlow I W M} {i : I}, DynamicCodeInjection c i → CodeInjection c i
) :=
CWE.dynamicCodeInjection_implies_codeInjection

theorem case_94_without_95 : (
open CWE CWE.NeutralizationExamples in CodeInjection (code .generated) [7,0,8] ∧ ¬ DynamicCodeInjection (code .generated) [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨code_generation_context, generated_is_not_dynamic⟩

theorem case_96_to_94 : (
open CWE in ∀ {I W M : Type} {c : CodeFlow I W M} {i : I}, SavedCodeInjection c i → CodeInjection c i
) :=
CWE.savedCodeInjection_implies_codeInjection

theorem case_94_without_96 : (
open CWE CWE.NeutralizationExamples in CodeInjection (code .dynamicEvaluation) [7,0,8] ∧ ¬ SavedCodeInjection (code .dynamicEvaluation) [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨dynamic_code_context.1, dynamic_is_not_saved⟩

theorem case_138_to_707 : (
open CWE in ∀ {I W M : Type} {s : SpecialElementFlow I W M} {i : I}, ImproperSpecialElementNeutralization s i → (∀ o, s.flow.SafeResult i o → s.intended i o) → ImproperNeutralization s.flow i
) :=
CWE.specialElements_with_safety_binding_imply_improperNeutralization

theorem case_138_preserves_content_policy : (
open CWE CWE.NeutralizationExamples in ImproperSpecialElementNeutralization contentElements [7,0,8] ∧ ¬ ImproperNeutralization contentFlow [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in ⟨injection_preserving_content.1.1, injection_preserving_content.2⟩

theorem case_74_to_707 : (
open CWE in ∀ {I W M : Type} {s : SpecialElementFlow I W M} {i : I}, DownstreamInjection s i → (∀ o, s.flow.SafeResult i o → s.intended i o) → ImproperNeutralization s.flow i
) :=
CWE.downstreamInjection_with_safety_binding_implies_improperNeutralization

theorem case_74_preserves_content_policy : (
open CWE CWE.NeutralizationExamples in DownstreamInjection contentElements [7,0,8] ∧ ¬ ImproperNeutralization contentFlow [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in injection_preserving_content

theorem case_116_to_707 : (
open CWE in ∀ {I W M S : Type} {e : OutputEncoding I W M S} {i : I}, ImproperOutputEncoding e i → (∀ o, e.flow.SafeResult i o → e.structureOf o = some (e.intendedStructure i)) → ImproperNeutralization e.flow i
) :=
CWE.outputEncoding_with_structure_binding_implies_improperNeutralization

theorem case_116_preserves_content_policy : (
open CWE CWE.NeutralizationExamples in ImproperOutputEncoding contentEncoding [7,0,8] ∧ ¬ ImproperNeutralization contentFlow [7,0,8]
) :=
open CWE CWE.NeutralizationExamples in structure_change_preserving_content

end VulnologyTests.Proofs.NeutralizationExamples
