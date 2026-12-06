import VulnologyExamples.QueryInformationExamples

namespace VulnologyTests.Proofs.QueryInformationExamples

theorem query_information_actual_index_exposes_surrounding_sensitive_text : (
@CWE.ImproperAuthorizationOfSensitiveIndex
  Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
  (CWE.QueryInformationRuntime.indexModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Input
        (CWE.QueryInformationRuntime.Input.query
          (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
        (@List.nil CWE.QueryInformationRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
  Unit.unit
) :=
CWE.QueryInformationExamples.actual_index_exposes_surrounding_sensitive_text

theorem query_information_actual_metadata_derivation_exposes_original_sensitive_fact : (
@CWE.SensitiveInformationThroughMetadata
  Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
  (CWE.QueryInformationRuntime.metadataModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Input
        (CWE.QueryInformationRuntime.Input.query
          (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@List.nil CWE.QueryInformationRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
  Unit.unit
) :=
CWE.QueryInformationExamples.actual_metadata_derivation_exposes_original_sensitive_fact

theorem query_information_safe_index_and_metadata_enforce_original_acl : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
            (@List.nil CWE.QueryInformationRuntime.Input)))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).failure
    (@none CWE.QueryInformationRuntime.Failure))
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.cons CWE.QueryInformationRuntime.Input
              (CWE.QueryInformationRuntime.Input.query
                (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
              (@List.nil CWE.QueryInformationRuntime.Input)))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.nil Nat)))
        (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
          (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            CWE.InformationExposureRuntime.Reading.denied)
          (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading)))))
    (And
      (Not
        (@CWE.ImproperAuthorizationOfSensitiveIndex Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
          (CWE.QueryInformationRuntime.indexModel CWE.QueryInformationRuntime.safe
            CWE.QueryInformationExamples.environment
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query
                  (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                (@List.cons CWE.QueryInformationRuntime.Input
                  (CWE.QueryInformationRuntime.Input.query
                    (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
                  (@List.nil CWE.QueryInformationRuntime.Input)))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
          Unit.unit))
      (Not
        (@CWE.SensitiveInformationThroughMetadata Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
          (CWE.QueryInformationRuntime.metadataModel CWE.QueryInformationRuntime.safe
            CWE.QueryInformationExamples.environment
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query
                  (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                (@List.cons CWE.QueryInformationRuntime.Input
                  (CWE.QueryInformationRuntime.Input.query
                    (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
                  (@List.nil CWE.QueryInformationRuntime.Input)))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
          Unit.unit))))
) :=
CWE.QueryInformationExamples.safe_index_and_metadata_enforce_original_acl

theorem query_information_directly_protected_does_not_imply_index_protected : (
And
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.direct (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.InformationExposureRuntime.Reading.denied)
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
              (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))))
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (@Eq (Option Bool)
      (CWE.QueryInformationRuntime.authorization CWE.QueryInformationExamples.environment
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 7 (instOfNatNat 7)))
      (@some Bool false)))
) :=
CWE.QueryInformationExamples.directly_protected_does_not_imply_index_protected

theorem query_information_unique_approved_query_gains_sensitive_knowledge : (
@CWE.SensitiveInformationThroughDataQueries
  Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
  (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
        (@List.nil CWE.QueryInformationRuntime.Query))))
  Unit.unit
) :=
CWE.QueryInformationExamples.unique_approved_query_gains_sensitive_knowledge

theorem query_information_genuine_multistage_differencing_infers_same_target : (
@CWE.SensitiveInformationThroughDataQueries
  Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
  (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
        (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
          (@List.nil CWE.QueryInformationRuntime.Query)))))
  Unit.unit
) :=
CWE.QueryInformationExamples.genuine_multistage_differencing_infers_same_target

theorem query_information_targeted_count_infers_membership_without_identity_in_answer : (
@CWE.SensitiveInformationThroughDataQueries
  Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
  (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
        (@List.nil CWE.QueryInformationRuntime.Query))))
  Unit.unit
) :=
CWE.QueryInformationExamples.targeted_count_infers_membership_without_identity_in_answer

theorem query_information_unique_query_does_not_return_target_identity : (
And
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat))))
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.count)
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.cons Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.nil Nat))))
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
) :=
CWE.QueryInformationExamples.unique_query_does_not_return_target_identity

theorem query_information_one_aggregate_reduces_worlds_without_learning_target : (
And
  (@Eq Nat
    (@List.length (Prod CWE.QueryInformationRuntime.World Nat)
      (CWE.QueryInformationExamples.firstKnowledge
          (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
              (@List.nil CWE.QueryInformationRuntime.Query)))).prior)
    (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
  (And
    (@Eq Nat
      (@List.length (Prod CWE.QueryInformationRuntime.World Nat)
        (CWE.QueryInformationExamples.firstKnowledge
            (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
                (@List.nil CWE.QueryInformationRuntime.Query)))).posterior)
      (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
    (Not
      (CWE.QueryInformationRuntime.Known
        (CWE.QueryInformationExamples.firstKnowledge
          (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
              (@List.nil CWE.QueryInformationRuntime.Query)))))))
) :=
CWE.QueryInformationExamples.one_aggregate_reduces_worlds_without_learning_target

theorem query_information_either_differencing_query_alone_leaves_target_uncertain : (
And
  (Not
    (CWE.QueryInformationRuntime.Known
      (CWE.QueryInformationExamples.firstKnowledge
        (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
            (@List.nil CWE.QueryInformationRuntime.Query))))))
  (Not
    (CWE.QueryInformationRuntime.Known
      (CWE.QueryInformationExamples.firstKnowledge
        (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
            (@List.nil CWE.QueryInformationRuntime.Query))))))
) :=
CWE.QueryInformationExamples.either_differencing_query_alone_leaves_target_uncertain

theorem query_information_safe_statistics_remain_real_useful_public_aggregates : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.safe
        (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
          (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
            (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
              (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
                (@List.nil CWE.QueryInformationRuntime.Query)))))).failure
    (@none CWE.QueryInformationRuntime.Failure))
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.safe
          (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
            (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
              (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
                (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
                  (@List.nil CWE.QueryInformationRuntime.Query)))))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@List.cons Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil Nat))))
        (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
          (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat))))
          (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
            (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 2 (instOfNatNat 2))
              (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat))))
            (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
              (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                  (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                  (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat))))
              (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading)))))))
    (And
      (@Eq Nat
        (@List.length (Prod CWE.QueryInformationRuntime.World Nat)
          (CWE.QueryInformationExamples.firstKnowledge
              (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.safe
                (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
                  (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
                    (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
                      (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
                        (@List.nil CWE.QueryInformationRuntime.Query))))))).posterior)
        (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
      (Not
        (CWE.QueryInformationRuntime.Known
          (CWE.QueryInformationExamples.firstKnowledge
            (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.safe
              (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
                (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
                  (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
                    (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
                      (@List.nil CWE.QueryInformationRuntime.Query)))))))))))
) :=
CWE.QueryInformationExamples.safe_statistics_remain_real_useful_public_aggregates

theorem query_information_explicit_alignment_of_inference_and_protected_metadata : (
@CWE.SensitiveInformationThroughMetadata
  Unit Nat CWE.QueryInformationRuntime.Knowledge Nat Nat
  (CWE.QueryInformationRuntime.inferredMetadataModel CWE.QueryInformationRuntime.raw
    CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
        (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
          (@List.nil CWE.QueryInformationRuntime.Query)))))
  Unit.unit
) :=
CWE.QueryInformationExamples.explicit_alignment_of_inference_and_protected_metadata

theorem query_information_safe_statistics_do_not_infer_confidential_fact : (
Not
  (@CWE.SensitiveInformationThroughDataQueries Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
    (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.safe
      CWE.QueryInformationExamples.environment
      (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.safe
        (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.total
          (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.other
            (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
              (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.count
                (@List.nil CWE.QueryInformationRuntime.Query)))))))
    Unit.unit)
) :=
CWE.QueryInformationExamples.safe_statistics_do_not_infer_confidential_fact

theorem query_information_no_actual_read_never_creates_statistical_knowledge : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment CWE.QueryInformationExamples.environment)
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) false)
            (@List.cons CWE.QueryInformationRuntime.Request
              (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.infer true)
              (@List.nil CWE.QueryInformationRuntime.Request))))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.noStatistics))
  (@Eq (List CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment CWE.QueryInformationExamples.environment)
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) false)
            (@List.cons CWE.QueryInformationRuntime.Request
              (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.infer true)
              (@List.nil CWE.QueryInformationRuntime.Request))))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).knowledge
    (@List.nil CWE.QueryInformationRuntime.Knowledge))
) :=
CWE.QueryInformationExamples.no_actual_read_never_creates_statistical_knowledge

theorem query_information_already_known_prior_cannot_manufacture_information_gain : (
@Eq (Option Bool)
  (@Option.map CWE.QueryInformationRuntime.Knowledge Bool
    (fun knowledge =>
      @List.any (Prod CWE.QueryInformationRuntime.World Nat) knowledge.prior fun candidate =>
        @bne Nat (@instBEqOfDecidableEq Nat instDecidableEqNat)
          (@Prod.snd CWE.QueryInformationRuntime.World Nat candidate) knowledge.fact)
    (@Except.toOption CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
        (let __src := CWE.QueryInformationExamples.environment;
        CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
          __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
          (@some (List CWE.QueryInformationRuntime.World)
            (@List.cons CWE.QueryInformationRuntime.World
              (CWE.QueryInformationExamples.world (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
              (@List.nil CWE.QueryInformationRuntime.World)))
          __src.target)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Input
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
              (@List.nil CWE.QueryInformationRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)))
  (@some Bool false)
) :=
CWE.QueryInformationExamples.already_known_prior_cannot_manufacture_information_gain

theorem query_information_not_every_output_difference_is_statistical_inference : (
And
  (@Eq (List CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).knowledge
    (@List.nil CWE.QueryInformationRuntime.Knowledge))
  (Not
    (@CWE.SensitiveInformationThroughDataQueries Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
      (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.raw
        CWE.QueryInformationExamples.environment
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
      Unit.unit))
) :=
CWE.QueryInformationExamples.not_every_output_difference_is_statistical_inference

theorem query_information_private_search_and_metadata_have_independent_policies : (
And
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess __src.metadataAccess
            (@some (List (Prod Nat Bool))
              (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 1 (instOfNatNat 1)) false)
                (@List.nil (Prod Nat Bool))))
            __src.queryAccess __src.candidates __src.target))
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query
                (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
              true)
            (@List.nil CWE.QueryInformationRuntime.Request)))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.InformationExposureRuntime.Reading.denied)
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess
            (@some (List (Prod (Prod Nat Nat) Bool))
              (@List.cons (Prod (Prod Nat Nat) Bool)
                (@Prod.mk (Prod Nat Nat) Bool
                  (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) false)
                (@List.nil (Prod (Prod Nat Nat) Bool))))
            __src.indexAccess __src.queryAccess __src.candidates __src.target))
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query
                (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
              true)
            (@List.nil CWE.QueryInformationRuntime.Request)))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.InformationExposureRuntime.Reading.denied)
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
) :=
CWE.QueryInformationExamples.private_search_and_metadata_have_independent_policies

theorem query_information_explicitly_forbidden_query_is_authorization_failure_not_202 : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess __src.metadataAccess __src.indexAccess
            (@some (List (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool))
              (@List.cons (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool)
                (@Prod.mk (Prod Nat CWE.QueryInformationRuntime.Query) Bool
                  (@Prod.mk Nat CWE.QueryInformationRuntime.Query (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                    CWE.QueryInformationExamples.unique)
                  false)
                (@List.nil (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool))))
            __src.candidates __src.target))
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
            (@List.cons CWE.QueryInformationRuntime.Request
              (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.infer true)
              (@List.nil CWE.QueryInformationRuntime.Request))))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.queryDenied))
  (@Eq (List CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.run (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw)
        (@some CWE.QueryInformationRuntime.Environment
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess __src.metadataAccess __src.indexAccess
            (@some (List (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool))
              (@List.cons (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool)
                (@Prod.mk (Prod Nat CWE.QueryInformationRuntime.Query) Bool
                  (@Prod.mk Nat CWE.QueryInformationRuntime.Query (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                    CWE.QueryInformationExamples.unique)
                  false)
                (@List.nil (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool))))
            __src.candidates __src.target))
        (@List.cons CWE.QueryInformationRuntime.Request
          (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
          (@List.cons CWE.QueryInformationRuntime.Request
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
            (@List.cons CWE.QueryInformationRuntime.Request
              (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.infer true)
              (@List.nil CWE.QueryInformationRuntime.Request))))
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).knowledge
    (@List.nil CWE.QueryInformationRuntime.Knowledge))
) :=
CWE.QueryInformationExamples.explicitly_forbidden_query_is_authorization_failure_not_202

theorem query_information_prior_candidate_evidence_is_explicit_and_unique : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
      (let __src := CWE.QueryInformationExamples.environment;
      CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization __src.originalAccess
        __src.metadataAccess __src.indexAccess __src.queryAccess (@none (List CWE.QueryInformationRuntime.World))
        __src.target)
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      CWE.QueryInformationRuntime.Failure.unknownCandidates))
  (And
    (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
      (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
        (let __src := CWE.QueryInformationExamples.environment;
        CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
          __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
          (@some (List CWE.QueryInformationRuntime.World) (@List.nil CWE.QueryInformationRuntime.World)) __src.target)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Input
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
              (@List.nil CWE.QueryInformationRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
      (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
        CWE.QueryInformationRuntime.Failure.emptyCandidates))
    (And
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
        (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
            (@some (List CWE.QueryInformationRuntime.World)
              (@List.cons CWE.QueryInformationRuntime.World
                (CWE.QueryInformationExamples.world (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                  (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
                (@List.cons CWE.QueryInformationRuntime.World
                  (CWE.QueryInformationExamples.world (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                    (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
                  (@List.nil CWE.QueryInformationRuntime.World))))
            __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
          CWE.QueryInformationRuntime.Failure.duplicateCandidate))
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
        (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
            (@some (List CWE.QueryInformationRuntime.World)
              (@List.cons CWE.QueryInformationRuntime.World
                (CWE.QueryInformationExamples.world (@OfNat.ofNat Nat 8 (instOfNatNat 8))
                  (@OfNat.ofNat Nat 3 (instOfNatNat 3)))
                (@List.nil CWE.QueryInformationRuntime.World)))
            __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
          CWE.QueryInformationRuntime.Failure.actualWorldMissing))))
) :=
CWE.QueryInformationExamples.prior_candidate_evidence_is_explicit_and_unique

theorem query_information_background_is_computed_and_source_cannot_self_declare_it : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
      (let __src := CWE.QueryInformationExamples.environment;
      CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization __src.originalAccess
        __src.metadataAccess __src.indexAccess __src.queryAccess
        (@some (List CWE.QueryInformationRuntime.World)
          (@List.cons CWE.QueryInformationRuntime.World
            (CWE.QueryInformationExamples.world (@OfNat.ofNat Nat 7 (instOfNatNat 7))
              (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
            (@List.cons CWE.QueryInformationRuntime.World
              (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
                (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (let __src := CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 8 (instOfNatNat 8));
                  CWE.QueryInformationRuntime.Document.mk (@OfNat.ofNat Nat 99 (instOfNatNat 99)) __src.public
                    __src.values __src.body __src.metadata))
                (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
                  (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                    CWE.QueryInformationExamples.publicDocument)
                  (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
                    (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                      (CWE.QueryInformationExamples.otherDocument (@OfNat.ofNat Nat 3 (instOfNatNat 3))))
                    (@List.nil (Prod Nat CWE.QueryInformationRuntime.Document)))))
              (@List.nil CWE.QueryInformationRuntime.World))))
        __src.target)
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      CWE.QueryInformationRuntime.Failure.backgroundMismatch))
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
      (let __src := CWE.QueryInformationExamples.environment;
      CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization __src.originalAccess
        __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates
        (@none CWE.QueryInformationRuntime.Target))
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      CWE.QueryInformationRuntime.Failure.unknownTarget))
) :=
CWE.QueryInformationExamples.background_is_computed_and_source_cannot_self_declare_it

theorem query_information_false_or_incomplete_observations_are_rejected : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (@List.cons CWE.QueryInformationRuntime.Observation
        (let __src :=
          CWE.QueryInformationExamples.firstObservation
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))));
        CWE.QueryInformationRuntime.Observation.mk __src.event
          (@List.cons Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)) (@List.nil Nat)) __src.complete)
        (@List.nil CWE.QueryInformationRuntime.Observation)))
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      CWE.QueryInformationRuntime.Failure.invalidObservation))
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (@List.cons CWE.QueryInformationRuntime.Observation
        (let __src :=
          CWE.QueryInformationExamples.firstObservation
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))));
        CWE.QueryInformationRuntime.Observation.mk __src.event __src.content false)
        (@List.nil CWE.QueryInformationRuntime.Observation)))
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
      CWE.QueryInformationRuntime.Failure.invalidObservation))
) :=
CWE.QueryInformationExamples.false_or_incomplete_observations_are_rejected

theorem query_information_unknown_and_duplicate_policies_never_default_to_permission : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.raw
        (let __src := CWE.QueryInformationExamples.environment;
        CWE.QueryInformationRuntime.Environment.mk __src.world (@none (List (Prod Nat Bool))) __src.authorization
          __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
        (CWE.QueryInformationExamples.request
          (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) CWE.QueryInformationExamples.unique
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.nil CWE.QueryInformationRuntime.Input) (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownSensitivity))
  (And
    (@Eq (Option CWE.QueryInformationRuntime.Failure)
      (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity
            (@none (List (Prod (Prod Nat Nat) Bool))) __src.originalAccess __src.metadataAccess __src.indexAccess
            __src.queryAccess __src.candidates __src.target)
          (CWE.QueryInformationExamples.request
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) CWE.QueryInformationExamples.unique
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.nil CWE.QueryInformationRuntime.Input) (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
      (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownAuthorization))
    (And
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.raw
            (let __src := CWE.QueryInformationExamples.environment;
            CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
              __src.originalAccess __src.metadataAccess __src.indexAccess
              (@some (List (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool))
                (@List.cons (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool)
                  (@Prod.mk (Prod Nat CWE.QueryInformationRuntime.Query) Bool
                    (@Prod.mk Nat CWE.QueryInformationRuntime.Query (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                      CWE.QueryInformationExamples.unique)
                    true)
                  (@List.cons (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool)
                    (@Prod.mk (Prod Nat CWE.QueryInformationRuntime.Query) Bool
                      (@Prod.mk Nat CWE.QueryInformationRuntime.Query (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        CWE.QueryInformationExamples.unique)
                      true)
                    (@List.nil (Prod (Prod Nat CWE.QueryInformationRuntime.Query) Bool)))))
              __src.candidates __src.target)
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)) CWE.QueryInformationExamples.unique
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.nil CWE.QueryInformationRuntime.Input)
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.ambiguousQueryAccess))
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.raw
            (let __src := CWE.QueryInformationExamples.environment;
            CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
              __src.originalAccess __src.metadataAccess
              (@some (List (Prod Nat Bool))
                (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 1 (instOfNatNat 1)) true)
                  (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 1 (instOfNatNat 1)) true)
                    (@List.nil (Prod Nat Bool)))))
              __src.queryAccess __src.candidates __src.target)
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query
                (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
              true)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.nil CWE.QueryInformationRuntime.Input)
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.ambiguousIndexAccess))))
) :=
CWE.QueryInformationExamples.unknown_and_duplicate_policies_never_default_to_permission

theorem query_information_all_missing_or_ambiguous_derived_policies_are_errors : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
    (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.raw
      (let __src := CWE.QueryInformationExamples.environment;
      CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
        (@none (List (Prod (Prod Nat Nat) Bool))) __src.metadataAccess __src.indexAccess __src.queryAccess
        __src.candidates __src.target)
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
      CWE.QueryInformationRuntime.Failure.unknownOriginalAccess))
  (And
    (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
      (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.raw
        (let __src := CWE.QueryInformationExamples.environment;
        CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
          __src.originalAccess (@none (List (Prod (Prod Nat Nat) Bool))) __src.indexAccess __src.queryAccess
          __src.candidates __src.target)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
      (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
        CWE.QueryInformationRuntime.Failure.unknownMetadataAccess))
    (And
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
        (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            (@some (List (Prod (Prod Nat Nat) Bool))
              (@List.cons (Prod (Prod Nat Nat) Bool)
                (@Prod.mk (Prod Nat Nat) Bool
                  (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) false)
                (@List.cons (Prod (Prod Nat Nat) Bool)
                  (@Prod.mk (Prod Nat Nat) Bool
                    (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                    false)
                  (@List.nil (Prod (Prod Nat Nat) Bool)))))
            __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationRuntime.Query.direct (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
          CWE.QueryInformationRuntime.Failure.ambiguousOriginalAccess))
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
        (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            __src.originalAccess
            (@some (List (Prod (Prod Nat Nat) Bool))
              (@List.cons (Prod (Prod Nat Nat) Bool)
                (@Prod.mk (Prod Nat Nat) Bool
                  (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) true)
                (@List.cons (Prod (Prod Nat Nat) Bool)
                  (@Prod.mk (Prod Nat Nat) Bool
                    (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) true)
                  (@List.nil (Prod (Prod Nat Nat) Bool)))))
            __src.indexAccess __src.queryAccess __src.candidates __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationRuntime.Query.metadata (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
          CWE.QueryInformationRuntime.Failure.ambiguousMetadataAccess))))
) :=
CWE.QueryInformationExamples.all_missing_or_ambiguous_derived_policies_are_errors

theorem query_information_corrupted_index_is_an_error_and_never_a_fallback_search : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
        (CWE.QueryInformationExamples.request
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          true)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
        (let __src :=
          CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.nil CWE.QueryInformationRuntime.Input) (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)));
        CWE.QueryInformationRuntime.Machine.mk __src.captures
          (@List.cons (Prod Nat (List Nat))
            (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
                (@List.cons Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.nil Nat))))
            (@List.nil (Prod Nat (List Nat))))
          __src.built __src.events __src.outputs __src.readings __src.observations __src.knowledge __src.remainingCells
          __src.pending __src.failure __src.trace)).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.indexMismatch))
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.build
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.alreadyBuilt))
) :=
CWE.QueryInformationExamples.corrupted_index_is_an_error_and_never_a_fallback_search

theorem query_information_unknown_input_actor_environment_and_read_are_logged : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe
        (@none CWE.QueryInformationRuntime.Environment)
        (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
        (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownEnvironment))
  (And
    (@Eq (Option CWE.QueryInformationRuntime.Failure)
      (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe
          (@some CWE.QueryInformationRuntime.Environment CWE.QueryInformationExamples.environment)
          (let __src := CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true;
          CWE.QueryInformationRuntime.Request.mk __src.occurrence __src.actor (@none CWE.QueryInformationRuntime.Input)
            __src.observation)
          (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
      (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownInput))
    (And
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe
            (@some CWE.QueryInformationRuntime.Environment CWE.QueryInformationExamples.environment)
            (let __src := CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true;
            CWE.QueryInformationRuntime.Request.mk __src.occurrence (@none Nat) __src.input __src.observation)
            (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownActor))
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationRuntime.query CWE.QueryInformationRuntime.safe CWE.QueryInformationExamples.environment
            (let __src :=
              CWE.QueryInformationExamples.request
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true;
            CWE.QueryInformationRuntime.Request.mk __src.occurrence __src.actor __src.input (@none Bool))
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)) CWE.QueryInformationExamples.unique
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
              (@List.nil CWE.QueryInformationRuntime.Input)
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownObservation))))
) :=
CWE.QueryInformationExamples.unknown_input_actor_environment_and_read_are_logged

theorem query_information_all_configured_query_forms_have_real_phase_behavior : (
And
  (@Eq Nat (@List.length CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.queries)
    (@OfNat.ofNat Nat 8 (instOfNatNat 8)))
  (And
    (∀ (query : CWE.QueryInformationRuntime.Query),
      @Membership.mem CWE.QueryInformationRuntime.Query (List CWE.QueryInformationRuntime.Query)
          (@List.instMembership CWE.QueryInformationRuntime.Query) CWE.QueryInformationExamples.queries query →
        And
          (@Eq (Option CWE.QueryInformationRuntime.Failure)
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
                (@List.cons CWE.QueryInformationRuntime.Input (CWE.QueryInformationRuntime.Input.query query)
                  (@List.nil CWE.QueryInformationRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).failure
            (@none CWE.QueryInformationRuntime.Failure))
          (@Eq Nat
            (@List.length CWE.QueryInformationRuntime.Event
              (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
                  (@List.cons CWE.QueryInformationRuntime.Input (CWE.QueryInformationRuntime.Input.query query)
                    (@List.nil CWE.QueryInformationRuntime.Input))
                  (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).events)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
    (And
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
            (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.unsupported
              (@List.nil CWE.QueryInformationRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unsupported))
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.safe
            (@some CWE.QueryInformationRuntime.Environment CWE.QueryInformationExamples.environment)
            (CWE.QueryInformationExamples.request
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique) true)
            (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.indexUnavailable))))
) :=
CWE.QueryInformationExamples.all_configured_query_forms_have_real_phase_behavior

theorem query_information_partial_public_prefix_preserves_pending_without_sensitive_access : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@List.nil Nat)))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List Nat)
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).pending
      (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))
    (And
      (@Eq (Option CWE.QueryInformationRuntime.Failure)
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Input
              (CWE.QueryInformationRuntime.Input.query
                (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
              (@List.nil CWE.QueryInformationRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).failure
        (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.writerFull))
      (And
        (Not
          (@CWE.ImproperAuthorizationOfSensitiveIndex Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
            (CWE.QueryInformationRuntime.indexModel CWE.QueryInformationRuntime.raw
              CWE.QueryInformationExamples.environment
              (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
                (@List.cons CWE.QueryInformationRuntime.Input
                  (CWE.QueryInformationRuntime.Input.query
                    (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                  (@List.nil CWE.QueryInformationRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))))
            Unit.unit))
        (Not
          (@CWE.SensitiveInformationThroughMetadata Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
            (CWE.QueryInformationRuntime.metadataModel CWE.QueryInformationRuntime.raw
              CWE.QueryInformationExamples.environment
              (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
                (@List.cons CWE.QueryInformationRuntime.Input
                  (CWE.QueryInformationRuntime.Input.query
                    (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                  (@List.nil CWE.QueryInformationRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))))
            Unit.unit)))))
) :=
CWE.QueryInformationExamples.partial_public_prefix_preserves_pending_without_sensitive_access

theorem query_information_partial_snippet_can_already_expose_surrounding_secret : (
And
  (@Eq (List Nat)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.nil CWE.QueryInformationRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)))).pending
    (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat)))
  (And
    (@Eq (Option CWE.QueryInformationRuntime.Failure)
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)))).failure
      (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.writerFull))
    (@CWE.ImproperAuthorizationOfSensitiveIndex Unit Nat CWE.QueryInformationRuntime.Observation Nat Nat
      (CWE.QueryInformationRuntime.indexModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query
              (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
            (@List.nil CWE.QueryInformationRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)))))
      Unit.unit))
) :=
CWE.QueryInformationExamples.partial_snippet_can_already_expose_surrounding_secret

theorem query_information_failed_statistic_keeps_partial_state_and_never_infers : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
          (@List.nil CWE.QueryInformationRuntime.Query))).failure
    (@none CWE.QueryInformationRuntime.Failure))
  (And
    (@Eq (Option CWE.QueryInformationRuntime.Failure)
      (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
            (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
              (@List.nil CWE.QueryInformationRuntime.Input)))
          (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))).failure
      (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.writerFull))
    (And
      (@Eq (List Nat)
        (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
            (@List.cons CWE.QueryInformationRuntime.Input
              (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
              (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
                (@List.nil CWE.QueryInformationRuntime.Input)))
            (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))).pending
        (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat)))
      (And
        (@Eq (List CWE.QueryInformationRuntime.Knowledge)
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
                  (@List.nil CWE.QueryInformationRuntime.Input)))
              (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))).knowledge
          (@List.nil CWE.QueryInformationRuntime.Knowledge))
        (@Eq (Option CWE.QueryInformationRuntime.Failure)
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@none Nat)).failure
          (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.unknownWriter)))))
) :=
CWE.QueryInformationExamples.failed_statistic_keeps_partial_state_and_never_infers

theorem query_information_failed_build_keeps_completed_original_captures_and_index : (
let broken :=
  let __src := CWE.QueryInformationExamples.environment;
  CWE.QueryInformationRuntime.Environment.mk
    (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
      (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        CWE.QueryInformationExamples.publicDocument)
      (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
        (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (let __src := CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7));
          CWE.QueryInformationRuntime.Document.mk __src.tag __src.public __src.values __src.body
            (CWE.InformationExposureRuntime.Expr.field (@OfNat.ofNat Nat 99 (instOfNatNat 99)))))
        (@List.nil (Prod Nat CWE.QueryInformationRuntime.Document))))
    __src.sensitivity __src.authorization __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
    __src.candidates __src.target;
let result :=
  CWE.QueryInformationRuntime.evaluate CWE.QueryInformationRuntime.raw
    (@some CWE.QueryInformationRuntime.Environment broken)
    (CWE.QueryInformationExamples.request CWE.QueryInformationRuntime.Input.build true)
    (CWE.QueryInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))));
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure) result.failure
    (@some CWE.QueryInformationRuntime.Failure
      (CWE.QueryInformationRuntime.Failure.content CWE.InformationExposureRuntime.Failure.unknownInformation)))
  (And
    (@Eq Nat (@List.length CWE.QueryInformationRuntime.Capture result.captures) (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (And
      (@Eq (List (Prod Nat (List Nat))) result.index
        (@List.cons (Prod Nat (List Nat))
          (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
              (@List.cons Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil Nat))))
          (@List.nil (Prod Nat (List Nat)))))
      (@Eq Bool result.built false)))
) :=
CWE.QueryInformationExamples.failed_build_keeps_completed_original_captures_and_index

theorem query_information_first_failure_and_ordered_secondary_errors_are_retained : (
let failed :=
  CWE.QueryInformationRuntime.fail
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Input
        (CWE.QueryInformationRuntime.Input.query
          (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
        (@List.nil CWE.QueryInformationRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2))))
    CWE.QueryInformationRuntime.Failure.unsupported;
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure) failed.failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.writerFull))
  (And
    (@Eq (List (Prod Nat (List Nat))) failed.outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
            (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat))))
        (@List.nil (Prod Nat (List Nat)))))
    (And (@Eq (List Nat) failed.pending (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat)))
      (And
        (@Eq (List CWE.QueryInformationRuntime.Trace) failed.trace
          (@HAppend.hAppend (List CWE.QueryInformationRuntime.Trace) (List CWE.QueryInformationRuntime.Trace)
            (List CWE.QueryInformationRuntime.Trace)
            (@instHAppendOfAppend (List CWE.QueryInformationRuntime.Trace)
              (@List.instAppend CWE.QueryInformationRuntime.Trace))
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
                (@List.cons CWE.QueryInformationRuntime.Input
                  (CWE.QueryInformationRuntime.Input.query
                    (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                  (@List.nil CWE.QueryInformationRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)))).trace
            (@List.cons CWE.QueryInformationRuntime.Trace
              (CWE.QueryInformationRuntime.Trace.error CWE.QueryInformationRuntime.Failure.unsupported)
              (@List.nil CWE.QueryInformationRuntime.Trace))))
        (@Eq (List CWE.QueryInformationRuntime.SummaryEvent) (CWE.QueryInformationRuntime.summary failed).trace
          (@HAppend.hAppend (List CWE.QueryInformationRuntime.SummaryEvent)
            (List CWE.QueryInformationRuntime.SummaryEvent) (List CWE.QueryInformationRuntime.SummaryEvent)
            (@instHAppendOfAppend (List CWE.QueryInformationRuntime.SummaryEvent)
              (@List.instAppend CWE.QueryInformationRuntime.SummaryEvent))
            (@List.map CWE.QueryInformationRuntime.Trace CWE.QueryInformationRuntime.SummaryEvent
              CWE.QueryInformationRuntime.redact
              (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
                  (@List.cons CWE.QueryInformationRuntime.Input
                    (CWE.QueryInformationRuntime.Input.query
                      (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
                    (@List.nil CWE.QueryInformationRuntime.Input))
                  (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)))).trace)
            (@List.cons CWE.QueryInformationRuntime.SummaryEvent
              (CWE.QueryInformationRuntime.SummaryEvent.error CWE.QueryInformationRuntime.Failure.unsupported)
              (@List.nil CWE.QueryInformationRuntime.SummaryEvent)))))))
) :=
CWE.QueryInformationExamples.first_failure_and_ordered_secondary_errors_are_retained

theorem query_information_every_fresh_execution_appends_full_ordered_redacted_audit : (
∀
  (operation : CWE.QueryInformationRuntime.Operation) (available : Option CWE.QueryInformationRuntime.Environment)
  (item : CWE.QueryInformationRuntime.Request) (state : CWE.QueryInformationRuntime.Machine)
  (history : List CWE.QueryInformationRuntime.Audit),
  @Eq (Option CWE.QueryInformationRuntime.Failure) state.failure (@none CWE.QueryInformationRuntime.Failure) →
    @Eq (Prod CWE.QueryInformationRuntime.Machine (List CWE.QueryInformationRuntime.Audit))
      (CWE.QueryInformationRuntime.execute operation available item state history)
      (@Prod.mk CWE.QueryInformationRuntime.Machine (List CWE.QueryInformationRuntime.Audit)
        (operation available item state)
        (@HAppend.hAppend (List CWE.QueryInformationRuntime.Audit) (List CWE.QueryInformationRuntime.Audit)
          (List CWE.QueryInformationRuntime.Audit)
          (@instHAppendOfAppend (List CWE.QueryInformationRuntime.Audit)
            (@List.instAppend CWE.QueryInformationRuntime.Audit))
          history
          (@List.cons CWE.QueryInformationRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.QueryInformationRuntime.Summary item.occurrence
              (CWE.QueryInformationRuntime.summary (operation available item state)))
            (@List.nil CWE.QueryInformationRuntime.Audit))))
) :=
CWE.QueryInformationExamples.every_fresh_execution_appends_full_ordered_redacted_audit

theorem query_information_failed_calls_preserve_history_before_inspecting_later_inputs : (
∀
  (operation : CWE.QueryInformationRuntime.Operation) (available : Option CWE.QueryInformationRuntime.Environment)
  (item : CWE.QueryInformationRuntime.Request) (state : CWE.QueryInformationRuntime.Machine)
  (history : List CWE.QueryInformationRuntime.Audit) (reason : CWE.QueryInformationRuntime.Failure),
  @Eq (Option CWE.QueryInformationRuntime.Failure) state.failure (@some CWE.QueryInformationRuntime.Failure reason) →
    @Eq (Prod CWE.QueryInformationRuntime.Machine (List CWE.QueryInformationRuntime.Audit))
      (CWE.QueryInformationRuntime.execute operation available item state history)
      (@Prod.mk CWE.QueryInformationRuntime.Machine (List CWE.QueryInformationRuntime.Audit) state history)
) :=
CWE.QueryInformationExamples.failed_calls_preserve_history_before_inspecting_later_inputs

theorem query_information_metadata_is_actual_projection_of_original_activity_value : (
And
  (@Eq (Except CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content)
    (CWE.InformationExposureRuntime.construct
      (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7))).values
      (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7))).metadata)
    (@Except.ok CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content
      (@List.cons Nat (@OfNat.ofNat Nat 9 (instOfNatNat 9)) (@List.nil Nat))))
  (@Eq (List (Prod Nat Nat)) (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7))).values
    (@List.cons (Prod Nat Nat)
      (@Prod.mk Nat Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 7 (instOfNatNat 7)))
      (@List.cons (Prod Nat Nat)
        (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 95 (instOfNatNat 95)))
        (@List.nil (Prod Nat Nat)))))
) :=
CWE.QueryInformationExamples.metadata_is_actual_projection_of_original_activity_value

theorem query_information_invalid_expressions_and_ambiguous_originals_are_explicit_errors : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Capture)
    (CWE.QueryInformationRuntime.capture
      (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
        (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7))))
        (@List.cons (Prod Nat CWE.QueryInformationRuntime.Document)
          (@Prod.mk Nat CWE.QueryInformationRuntime.Document (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7))))
          (@List.nil (Prod Nat CWE.QueryInformationRuntime.Document))))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
    (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Capture
      CWE.QueryInformationRuntime.Failure.ambiguousDocument))
  (And
    (@Eq (Except CWE.QueryInformationRuntime.Failure Nat)
      (CWE.QueryInformationRuntime.statistic
        (CWE.QueryInformationRuntime.Statistic.sum
          (CWE.InformationExposureRuntime.Expr.project (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@List.cons CWE.QueryInformationRuntime.Capture
          (CWE.QueryInformationRuntime.Capture.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7)))
            (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
              (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))
            (@List.cons Nat (@OfNat.ofNat Nat 9 (instOfNatNat 9)) (@List.nil Nat)))
          (@List.nil CWE.QueryInformationRuntime.Capture)))
      (@Except.error CWE.QueryInformationRuntime.Failure Nat
        (CWE.QueryInformationRuntime.Failure.content CWE.InformationExposureRuntime.Failure.invalidProjection)))
    (And
      (@Eq (Except CWE.QueryInformationRuntime.Failure Nat)
        (CWE.QueryInformationRuntime.statistic
          (CWE.QueryInformationRuntime.Statistic.sum
            ((CWE.InformationExposureRuntime.Expr.field (@OfNat.ofNat Nat 0 (instOfNatNat 0))).append
              (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 1 (instOfNatNat 1)))))
          (@List.cons CWE.QueryInformationRuntime.Capture
            (CWE.QueryInformationRuntime.Capture.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (CWE.QueryInformationExamples.privateDocument (@OfNat.ofNat Nat 7 (instOfNatNat 7)))
              (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
                (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                  (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))
              (@List.cons Nat (@OfNat.ofNat Nat 9 (instOfNatNat 9)) (@List.nil Nat)))
            (@List.nil CWE.QueryInformationRuntime.Capture)))
        (@Except.error CWE.QueryInformationRuntime.Failure Nat CWE.QueryInformationRuntime.Failure.nonscalarTarget))
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge)
        (CWE.QueryInformationRuntime.inferData CWE.QueryInformationRuntime.raw
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world
            (@some (List (Prod Nat Bool))
              (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 7 (instOfNatNat 7)) false)
                (@List.nil (Prod Nat Bool))))
            __src.authorization __src.originalAccess __src.metadataAccess __src.indexAccess __src.queryAccess
            __src.candidates __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
              (@List.cons CWE.QueryInformationRuntime.Input
                (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
                (@List.nil CWE.QueryInformationRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).observations)
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Knowledge
          CWE.QueryInformationRuntime.Failure.targetNotSensitive))))
) :=
CWE.QueryInformationExamples.invalid_expressions_and_ambiguous_originals_are_explicit_errors

theorem query_information_nonstatistical_search_cannot_fill_posterior : (
And
  (@Eq (Option CWE.QueryInformationRuntime.Failure)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
            (@List.nil CWE.QueryInformationRuntime.Input)))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).failure
    (@some CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Failure.noStatistics))
  (@Eq (List CWE.QueryInformationRuntime.Knowledge)
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
          (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
            (@List.nil CWE.QueryInformationRuntime.Input)))
        (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).knowledge
    (@List.nil CWE.QueryInformationRuntime.Knowledge))
) :=
CWE.QueryInformationExamples.nonstatistical_search_cannot_fill_posterior

theorem query_information_learned_history_snapshot_survives_later_queries : (
let before :=
  CWE.QueryInformationExamples.inferred CWE.QueryInformationRuntime.raw
    (@List.cons CWE.QueryInformationRuntime.Query CWE.QueryInformationExamples.unique
      (@List.nil CWE.QueryInformationRuntime.Query));
let after :=
  CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
    (@List.cons CWE.QueryInformationRuntime.Input
      (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
      (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
        (@List.cons CWE.QueryInformationRuntime.Input
          (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.total)
          (@List.nil CWE.QueryInformationRuntime.Input))))
    (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)));
And (@Eq (Option CWE.QueryInformationRuntime.Failure) after.failure (@none CWE.QueryInformationRuntime.Failure))
  (And (@Eq (List CWE.QueryInformationRuntime.Knowledge) after.knowledge before.knowledge)
    (And
      (CWE.QueryInformationRuntime.verifiedKnowledge CWE.QueryInformationRuntime.raw
        CWE.QueryInformationExamples.environment after (CWE.QueryInformationExamples.firstKnowledge before))
      (And
        (@Eq Nat
          (@List.length CWE.QueryInformationRuntime.Observation
            (CWE.QueryInformationExamples.firstKnowledge before).history)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
        (@Eq Nat (@List.length CWE.QueryInformationRuntime.Observation after.observations)
          (@OfNat.ofNat Nat 2 (instOfNatNat 2))))))
) :=
CWE.QueryInformationExamples.learned_history_snapshot_survives_later_queries

theorem query_information_previously_learned_sensitive_fact_remains_202 : (
@CWE.SensitiveInformationThroughDataQueries
  Unit CWE.QueryInformationRuntime.Knowledge Nat Nat
  (CWE.QueryInformationRuntime.inferenceModel CWE.QueryInformationRuntime.raw CWE.QueryInformationExamples.environment
    (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
      (@List.cons CWE.QueryInformationRuntime.Input
        (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.unique)
        (@List.cons CWE.QueryInformationRuntime.Input CWE.QueryInformationRuntime.Input.infer
          (@List.cons CWE.QueryInformationRuntime.Input
            (CWE.QueryInformationRuntime.Input.query CWE.QueryInformationExamples.total)
            (@List.nil CWE.QueryInformationRuntime.Input))))
      (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))))
  Unit.unit
) :=
CWE.QueryInformationExamples.previously_learned_sensitive_fact_remains_202

theorem query_information_searches_only_consume_matching_document_acl : (
And
  (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
    (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.safe
      (let __src := CWE.QueryInformationExamples.environment;
      CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
        (@some (List (Prod (Prod Nat Nat) Bool))
          (@List.cons (Prod (Prod Nat Nat) Bool)
            (@Prod.mk (Prod Nat Nat) Bool
              (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) false)
            (@List.nil (Prod (Prod Nat Nat) Bool))))
        __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
    (@Except.ok CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
      (CWE.QueryInformationRuntime.Answer.mk (@List.nil Nat) (@List.nil Nat) true)))
  (And
    (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
      (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.raw
        (let __src := CWE.QueryInformationExamples.environment;
        CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
          (@some (List (Prod (Prod Nat Nat) Bool))
            (@List.cons (Prod (Prod Nat Nat) Bool)
              (@Prod.mk (Prod Nat Nat) Bool
                (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))) false)
              (@List.nil (Prod (Prod Nat Nat) Bool))))
          __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
      (@Except.ok CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
        (CWE.QueryInformationRuntime.Answer.mk
          (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
            (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
              (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))
          (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat)) true)))
    (And
      (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
        (CWE.QueryInformationRuntime.answer CWE.QueryInformationRuntime.safe
          (let __src := CWE.QueryInformationExamples.environment;
          CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
            (@some (List (Prod (Prod Nat Nat) Bool))
              (@List.cons (Prod (Prod Nat Nat) Bool)
                (@Prod.mk (Prod Nat Nat) Bool
                  (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 1 (instOfNatNat 1))) true)
                (@List.nil (Prod (Prod Nat Nat) Bool))))
            __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11))))
        (@Except.error CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
          CWE.QueryInformationRuntime.Failure.unknownOriginalAccess))
      (And
        (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
          (CWE.QueryInformationRuntime.actualAnswer CWE.QueryInformationRuntime.safe
            (let __src := CWE.QueryInformationExamples.environment;
            CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
              (@some (List (Prod (Prod Nat Nat) Bool))
                (@List.cons (Prod (Prod Nat Nat) Bool)
                  (@Prod.mk (Prod Nat Nat) Bool
                    (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                    false)
                  (@List.nil (Prod (Prod Nat Nat) Bool))))
              __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.safe
                (@List.nil CWE.QueryInformationRuntime.Input)
                (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).index)
          (@Except.ok CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
            (CWE.QueryInformationRuntime.Answer.mk (@List.nil Nat) (@List.nil Nat) true)))
        (@Eq (Except CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer)
          (CWE.QueryInformationRuntime.actualAnswer CWE.QueryInformationRuntime.raw
            (let __src := CWE.QueryInformationExamples.environment;
            CWE.QueryInformationRuntime.Environment.mk __src.world __src.sensitivity __src.authorization
              (@some (List (Prod (Prod Nat Nat) Bool))
                (@List.cons (Prod (Prod Nat Nat) Bool)
                  (@Prod.mk (Prod Nat Nat) Bool
                    (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                    false)
                  (@List.nil (Prod (Prod Nat Nat) Bool))))
              __src.metadataAccess __src.indexAccess __src.queryAccess __src.candidates __src.target)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (CWE.QueryInformationRuntime.Query.search (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
            (CWE.QueryInformationExamples.workflow CWE.QueryInformationRuntime.raw
                (@List.nil CWE.QueryInformationRuntime.Input)
                (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)))).index)
          (@Except.ok CWE.QueryInformationRuntime.Failure CWE.QueryInformationRuntime.Answer
            (CWE.QueryInformationRuntime.Answer.mk
              (@List.cons Nat (@OfNat.ofNat Nat 11 (instOfNatNat 11))
                (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
                  (@List.cons Nat (@OfNat.ofNat Nat 6 (instOfNatNat 6)) (@List.nil Nat))))
              (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat)) true))))))
) :=
CWE.QueryInformationExamples.searches_only_consume_matching_document_acl

theorem case_612_unindexed_metadata_still_exposes_original_fact : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in
  let metadata := metadataModel raw environment (workflow raw [.query (.metadata 0)])
  let index : SensitiveSearchIndex Unit _ _ _ _ := ⟨metadata, fun _ _ _ => False⟩
  SensitiveInformationThroughMetadata index.derived () ∧ ¬ ImproperAuthorizationOfSensitiveIndex index ()
) :=
open CWE.QueryInformationExamples in
  ⟨actual_metadata_derivation_exposes_original_sensitive_fact, fun ⟨_, _, _, _, _, impossible, _⟩ => impossible⟩

theorem case_202_statistical_inference_can_have_authorized_originals : (
open CWE CWE.QueryInformationRuntime CWE.QueryInformationExamples in
  let execution := inferred raw [total,other]
  let sources := { inferredMetadataModel raw environment execution with originalProtected := fun _ _ => False }
  SensitiveInformationThroughDataQueries (inferenceModel raw environment execution) () ∧
    ¬ SensitiveInformationThroughMetadata sources ()
) :=
open CWE.QueryInformationExamples in
  ⟨genuine_multistage_differencing_infers_same_target, fun ⟨_, _, _, _, _, _, impossible, _⟩ => impossible⟩

end VulnologyTests.Proofs.QueryInformationExamples
