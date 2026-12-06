import VulnologyTests.Assert
import VulnologyExamples.StructuralElementsExamples

namespace VulnologyTests.Rejections.StructuralElementsExamples

-- structural-elements-238-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperIncompleteStructuralElementHandling (structuralCompleteness repaired) incomplete
) :=
CWE.StructuralElementsExamples.incomplete_structural

-- structural-elements-239-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness repaired) atomicIncomplete
) :=
CWE.StructuralElementsExamples.incomplete_atomic

-- structural-elements-237-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling (structures repaired) complete
) :=
CWE.StructuralElementsExamples.valid_structure_bad_processing

-- structural-elements-atomic-structural-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) atomicIncomplete
) :=
CWE.StructuralElementsExamples.incomplete_structural

-- structural-elements-atomic-complex-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling (structures raw) atomicIncomplete
) :=
CWE.StructuralElementsExamples.incomplete_in_complex_context

-- structural-elements-complete-incomplete-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness broken) complete
) :=
CWE.incompleteStructuralElementHandling_implies_failureToHandleIncompleteElement CWE.StructuralElementsExamples.incomplete_structural

-- structural-elements-valid-invalid-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperSyntacticStructureHandling ((structures broken).syntaxHandling (fun _ wire => Complete wire)) complete
) :=
CWE.StructuralElementsExamples.incomplete_with_invalidity_binding

-- structural-elements-no-element-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness raw) []
) :=
CWE.StructuralElementsExamples.incomplete_atomic

-- structural-elements-optional-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in FailureToHandleIncompleteElement (completeness raw) optional
) :=
CWE.StructuralElementsExamples.incomplete_atomic

-- structural-elements-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ¬ ImproperIncompleteStructuralElementHandling (structuralCompleteness raw) incomplete
) :=
CWE.StructuralElementsExamples.repaired_structural_completeness_safe CWE.StructuralElementsExamples.incomplete

-- structural-elements-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.ElementProtocol CWE.StructuralElementsExamples in ImproperStructuralElementHandling unobserved complete
) :=
CWE.StructuralElementsExamples.valid_structure_bad_processing

end VulnologyTests.Rejections.StructuralElementsExamples
