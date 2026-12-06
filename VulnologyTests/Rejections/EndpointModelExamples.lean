import VulnologyTests.Assert
import VulnologyExamples.EndpointModelExamples

namespace VulnologyTests.Rejections.EndpointModelExamples

-- 437-reject-current-agreement-as-completeness
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel (model .unchecked topology (known normal)) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by rw [incomplete_iff]; decide

-- 437-reject-containment-as-completeness
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel (model .checked topology (known conflicting)) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by rw [incomplete_iff]; decide

-- 437-reject-ordinary-role-as-witness
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .unchecked ordinary (known conflicting)) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by rw [incomplete_iff]; decide

-- 437-reject-unused-model-as-witness
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .abortBefore topology (known conflicting)) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by rw [incomplete_iff]; decide

-- 437-reject-unknown-topology-as-safe
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in CWE.ParserModelAssessment.assess none .unchecked (evaluate .unchecked environment (some normal) machine request).2 = .ok false
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by rfl

end VulnologyTests.Rejections.EndpointModelExamples
