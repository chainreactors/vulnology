import VulnologyExamples.StructuralConsistencyExamples

namespace VulnologyTests.Proofs.StructuralConsistencyExamples

theorem structure_agreement_pair : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) pair
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair

theorem structure_agreement_third : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model raw) thirdMismatch
) :=
CWE.StructuralConsistencyExamples.third_element_matters

theorem structure_agreement_agrees : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling (model raw) correct
) :=
CWE.StructuralConsistencyExamples.same_versions_safe

theorem structure_agreement_singleton : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling (model raw) singleton
) :=
CWE.StructuralConsistencyExamples.one_element_insufficient

theorem structure_agreement_duplicate : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling (model raw) duplicateEvidence
) :=
CWE.StructuralConsistencyExamples.duplicate_identity_insufficient

theorem structure_agreement_atomic : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling (model raw) unrelatedAtomic
) :=
CWE.StructuralConsistencyExamples.unrelated_atomic_not_participant

theorem structure_agreement_not_required : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ∀ input, ¬ ImproperInconsistentStructuralElementHandling notRequired input
) :=
CWE.StructuralConsistencyExamples.no_required_agreement

theorem structure_agreement_unobserved : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ ImproperInconsistentStructuralElementHandling unobserved pair
) :=
CWE.StructuralConsistencyExamples.no_observation

theorem structure_agreement_correct_rejection : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ∀ input, ¬ ImproperInconsistentStructuralElementHandling (model (fun _ => none)) input
) :=
CWE.StructuralConsistencyExamples.correct_rejection

theorem structure_agreement_repaired_all : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ∀ input, ¬ ImproperInconsistentStructuralElementHandling (model repaired) input
) :=
CWE.StructuralConsistencyExamples.repaired_all_safe

theorem structure_agreement_bound_neutralization : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperNeutralization (model raw).observed.flow pair
) :=
CWE.StructuralConsistencyExamples.inconsistent_pair_violates_boundary

theorem structure_agreement_first_two : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperInconsistentStructuralElementHandling (model firstTwo) thirdMismatch
) :=
CWE.StructuralConsistencyExamples.first_two_misses_third

theorem structure_agreement_partial_group : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ¬ (model raw).mustAgree thirdMismatch [record 0 7, record 1 7]
) :=
CWE.StructuralConsistencyExamples.partial_group_not_required

theorem structure_agreement_lifts_237 : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperStructuralElementHandling (model raw).structuralHandling pair
) :=
CWE.inconsistentStructuralElementHandling_implies_improperStructuralElementHandling CWE.StructuralConsistencyExamples.inconsistent_pair

theorem structure_agreement_lifts_228 : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in ImproperSyntacticStructureHandling ((model raw).observed.syntaxHandling (model raw).Inconsistent) pair
) :=
CWE.inconsistentStructuralElementHandling_implies_improperSyntacticStructureHandling CWE.StructuralConsistencyExamples.inconsistent_pair

theorem structure_agreement_repair_accepts : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in repaired correct = some [7, 7]
) :=
by rfl

theorem structure_agreement_repair_rejects_pair : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in repaired pair = none
) :=
by rfl

theorem structure_agreement_repair_rejects_third : (
open CWE CWE.ElementProtocol CWE.StructuralConsistencyExamples in repaired thirdMismatch = none
) :=
by rfl

end VulnologyTests.Proofs.StructuralConsistencyExamples
