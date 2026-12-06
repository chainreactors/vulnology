import VulnologyTests.Assert
import VulnologyExamples.QueryInformationExamples

namespace VulnologyTests.Rejections.QueryInformationExamples

-- query-information-search-difference-as-statistical-inference-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in SensitiveInformationThroughDataQueries (inferenceModel raw environment (workflow raw [.query (.search 11)])) ()
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in not_every_output_difference_is_statistical_inference.2

-- query-information-fewer-worlds-as-known-target-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in Known (firstKnowledge (inferred raw [total]))
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in one_aggregate_reduces_worlds_without_learning_target.2.2

-- query-information-direct-protection-as-index-protection-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in ¬ ImproperAuthorizationOfSensitiveIndex (indexModel raw environment (workflow raw [.query (.search 11)])) ()
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in actual_index_exposes_surrounding_sensitive_text

-- query-information-metadata-as-harmless-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in ¬ SensitiveInformationThroughMetadata (metadataModel raw environment (workflow raw [.query (.metadata 0)])) ()
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in actual_metadata_derivation_exposes_original_sensitive_fact

-- query-information-unknown-candidates-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in (inferData raw { environment with candidates := none } 1 (workflow raw [.query unique]).observations).isOk = true
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in by rfl

-- query-information-incomplete-statistic-as-complete-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in (workflow raw [.query unique,.infer] (some 0)).failure = none
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in by rfl

-- query-information-source-background-self-report-overclaim
expect_proof_error
example : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in (inferData raw { environment with candidates := some [world 7 4,[(0,{ privateDocument 8 with tag := 99 }),(1,publicDocument),(2,otherDocument 3)]] } 1 (workflow raw [.query unique]).observations).isOk = true
) :=
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in by rfl

end VulnologyTests.Rejections.QueryInformationExamples
