import VulnologyTests.Assert
import VulnologyExamples.ParserInteractionExamples

namespace VulnologyTests.Rejections.ParserInteractionExamples

-- interaction-reject-contained-parser-difference-as-436
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in InterpretationConflict (model (known conflicting) (observation conflicting false false (some .securityDisagreement)) approved) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in by rw [conflict_iff]; decide

-- interaction-reject-nonconforming-pair-as-435
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ImproperInteraction (model (known conflicting) (observation conflicting false true none) incorrectSpecification).toComponentInteraction ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in by exact independent_conformance_establishes_435

-- interaction-reject-unrelated-action-as-perception
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in InterpretationConflict { model (known conflicting) (observation conflicting false true none) approved with actsOnPerception := fun _ _ _ _ _ _ _ => False } ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in by exact nonconformance_does_not_erase_436

-- interaction-reject-failed-dispatch-erases-action
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (CWE.ParserInteractionRuntime.execute .abortAfter environment (some conflicting) initial request).1.actions = initial.actions
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in by decide

end VulnologyTests.Rejections.ParserInteractionExamples
