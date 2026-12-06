import VulnologyExamples.StructuralElementsExamples

namespace VulnologyTests.Proofs.StructuralElementsExamples

theorem structural_elements_incomplete_structural : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) incomplete
) :=
CWE.StructuralElementsExamples.incomplete_structural

theorem structural_elements_incomplete_atomic : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness raw) atomicIncomplete
) :=
CWE.StructuralElementsExamples.incomplete_atomic

theorem structural_elements_atomic_not_structural : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) atomicIncomplete
) :=
CWE.StructuralElementsExamples.atomic_not_structural

theorem structural_elements_atomic_not_complex : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperStructuralElementHandling (structures raw) atomicIncomplete
) :=
CWE.StructuralElementsExamples.atomic_not_complex

theorem structural_elements_partial : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) partiallySpecified
) :=
CWE.StructuralElementsExamples.partial_specification

theorem structural_elements_duplicate_parts : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) repeatedParts
) :=
CWE.StructuralElementsExamples.duplicate_not_second_component

theorem structural_elements_optional : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ FailureToHandleIncompleteElement (completeness raw) optional
) :=
CWE.StructuralElementsExamples.optional_safe

theorem structural_elements_no_element : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ FailureToHandleIncompleteElement (completeness raw) []
) :=
CWE.StructuralElementsExamples.no_element_not_incomplete

theorem structural_elements_complete : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperStructuralElementHandling (structures raw) complete
) :=
CWE.StructuralElementsExamples.complete_safe

theorem structural_elements_valid_processing_error : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling (structures broken) complete
) :=
CWE.StructuralElementsExamples.valid_structure_bad_processing

theorem structural_elements_valid_not_228 : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperSyntacticStructureHandling ((structures broken).syntaxHandling (fun _ wire => Complete wire)) complete
) :=
CWE.StructuralElementsExamples.valid_structure_not_228

theorem structural_elements_valid_not_incomplete : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ FailureToHandleIncompleteElement (completeness broken) complete
) :=
CWE.StructuralElementsExamples.complete_processing_error_not_incompleteness

theorem structural_elements_no_observation : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperStructuralElementHandling unobserved complete
) :=
CWE.StructuralElementsExamples.no_observation

theorem structural_elements_repaired_structures : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ∀ input, ¬ ImproperStructuralElementHandling (structures repaired) input
) :=
CWE.StructuralElementsExamples.repaired_structures_safe

theorem structural_elements_repaired_elements : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ∀ input, ¬ FailureToHandleIncompleteElement (completeness repaired) input
) :=
CWE.StructuralElementsExamples.repaired_elements_safe

theorem structural_elements_repaired_structural_completeness : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ∀ input, ¬ ImproperIncompleteStructuralElementHandling (structuralCompleteness repaired) input
) :=
CWE.StructuralElementsExamples.repaired_structural_completeness_safe

theorem structural_elements_context_binding : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling (structures raw) incomplete
) :=
CWE.StructuralElementsExamples.incomplete_in_complex_context

theorem structural_elements_invalidity_binding : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperSyntacticStructureHandling ((structures raw).syntaxHandling (fun _ wire => Complete wire)) incomplete
) :=
CWE.StructuralElementsExamples.incomplete_with_invalidity_binding

theorem structural_elements_238_lifts_239 : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness raw) incomplete
) :=
CWE.incompleteStructuralElementHandling_implies_failureToHandleIncompleteElement CWE.StructuralElementsExamples.incomplete_structural

theorem structural_elements_238_lifts_237 : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling (structures raw) incomplete
) :=
CWE.incompleteStructuralElementHandling_implies_improperStructuralElementHandling CWE.StructuralElementsExamples.incomplete_structural

theorem structural_elements_239_lifts_228 : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperSyntacticStructureHandling ((completeness raw).observed.syntaxHandling (completeness raw).Missing) atomicIncomplete
) :=
CWE.incompleteElementHandling_implies_improperSyntacticStructureHandling CWE.StructuralElementsExamples.incomplete_atomic

theorem structural_elements_repair_accepts_complete : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in repaired complete = some [7]
) :=
by rfl

theorem structural_elements_repair_rejects_incomplete : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in repaired incomplete = none
) :=
by rfl

theorem structural_elements_repair_accepts_optional : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in repaired optional = some [7]
) :=
by rfl

end VulnologyTests.Proofs.StructuralElementsExamples
