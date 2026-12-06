import VulnologyExamples.InformationTransferExamples

namespace VulnologyTests.Proofs.InformationTransferExamples

theorem information_transfer_full_raw_input_domain_is_complete : (
∀ (input : CWE.InformationTransferRuntime.Input),
  @Membership.mem CWE.InformationTransferRuntime.Input (List CWE.InformationTransferRuntime.Input)
    (@List.instMembership CWE.InformationTransferRuntime.Input) CWE.InformationTransferExamples.inputs input
) :=
CWE.InformationTransferExamples.full_raw_input_domain_is_complete

theorem information_transfer_finite_domain_cardinality : (
And
  (@Eq Nat (@List.length CWE.InformationTransferRuntime.Input CWE.InformationTransferExamples.inputs)
    (@OfNat.ofNat Nat 37 (instOfNatNat 37)))
  (@Eq Nat
    (@List.length
      (Prod CWE.InformationTransferRuntime.Key
        (Prod CWE.InformationTransferRuntime.Format
          (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience)))
      CWE.InformationTransferExamples.legal)
    (@OfNat.ofNat Nat 24 (instOfNatNat 24)))
) :=
CWE.InformationTransferExamples.finite_domain_cardinality

theorem information_transfer_all_legal_workflows_clean_and_genuinely_share : (
∀
  (args :
    Prod CWE.InformationTransferRuntime.Key
      (Prod CWE.InformationTransferRuntime.Format
        (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))),
  @Membership.mem
      (Prod CWE.InformationTransferRuntime.Key
        (Prod CWE.InformationTransferRuntime.Format
          (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience)))
      (List
        (Prod CWE.InformationTransferRuntime.Key
          (Prod CWE.InformationTransferRuntime.Format
            (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))))
      (@List.instMembership
        (Prod CWE.InformationTransferRuntime.Key
          (Prod CWE.InformationTransferRuntime.Format
            (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))))
      CWE.InformationTransferExamples.legal args →
    let result :=
      CWE.InformationTransferExamples.workflow CWE.InformationTransferRuntime.safe
        (@Prod.fst CWE.InformationTransferRuntime.Key
          (Prod CWE.InformationTransferRuntime.Format
            (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))
          args)
        (@Prod.fst CWE.InformationTransferRuntime.Format
          (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience)
          (@Prod.snd CWE.InformationTransferRuntime.Key
            (Prod CWE.InformationTransferRuntime.Format
              (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))
            args))
        (@Prod.fst CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience
          (@Prod.snd CWE.InformationTransferRuntime.Format
            (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience)
            (@Prod.snd CWE.InformationTransferRuntime.Key
              (Prod CWE.InformationTransferRuntime.Format
                (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))
              args)))
        (@Prod.snd CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience
          (@Prod.snd CWE.InformationTransferRuntime.Format
            (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience)
            (@Prod.snd CWE.InformationTransferRuntime.Key
              (Prod CWE.InformationTransferRuntime.Format
                (Prod CWE.InformationTransferRuntime.TargetKey CWE.InformationTransferRuntime.Audience))
              args)))
        false (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
    And (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment result)
      (And
        (Not
          (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
            CWE.InformationTransferRuntime.Receiver
            (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment result) Unit.unit))
        (And
          (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
            (@none CWE.InformationTransferRuntime.Failure))
          (And
            (@Eq Nat (@List.length CWE.InformationTransferRuntime.Capture result.captures)
              (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
            (And
              (@Eq Nat (@List.length CWE.InformationTransferRuntime.Snapshot result.snapshots)
                (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
              (And
                (@Eq Nat (@List.length CWE.InformationTransferRuntime.Share result.shares)
                  (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
                (@Eq Nat
                  (@List.length Nat (@List.flatMap (Prod Nat (List Nat)) Nat (@Prod.snd Nat (List Nat)) result.outputs))
                  (@OfNat.ofNat Nat 2 (instOfNatNat 2))))))))
) :=
CWE.InformationTransferExamples.all_legal_workflows_clean_and_genuinely_share

theorem information_transfer_actual_unremoved_active_resource_is_212 : (
@CWE.ImproperRemovalBeforeStorageOrTransfer
  Unit CWE.InformationTransferRuntime.Capture CWE.InformationTransferRuntime.Snapshot Nat
  CWE.InformationTransferRuntime.Target CWE.InformationTransferRuntime.Receiver
  (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.InformationTransferExamples.actual_unremoved_active_resource_is_212

theorem information_transfer_intended_developer_disclosure_of_stakeholder_sensitive_data_is_213 : (
@CWE.ExposureDueToIncompatiblePolicies
  Unit CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Receiver
  (CWE.InformationTransferRuntime.policyModel CWE.InformationTransferExamples.environment
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.InformationTransferExamples.intended_developer_disclosure_of_stakeholder_sensitive_data_is_213

theorem information_transfer_available_without_read_still_establishes_212_and_213 : (
And
  (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
    CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@CWE.ExposureDueToIncompatiblePolicies Unit CWE.InformationTransferRuntime.Snapshot Nat
      CWE.InformationTransferRuntime.Receiver
      (CWE.InformationTransferRuntime.policyModel CWE.InformationTransferExamples.environment
        (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit)
    (And
      (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
        (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
            CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
            CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).readings
        (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
          (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            CWE.InformationExposureRuntime.Reading.notRequested)
          (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
      (Not
        (@CWE.ExposureOfSensitiveInformation Unit CWE.InformationTransferRuntime.Snapshot Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.exposureModel CWE.InformationTransferExamples.environment
            (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
              CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
              CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
              (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
          Unit.unit))))
) :=
CWE.InformationTransferExamples.available_without_read_still_establishes_212_and_213

theorem information_transfer_actual_read_of_same_retained_information_is_200 : (
@CWE.ExposureOfSensitiveInformation
  Unit CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Receiver
  (CWE.InformationTransferRuntime.exposureModel CWE.InformationTransferExamples.environment
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest true
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.InformationTransferExamples.actual_read_of_same_retained_information_is_200

theorem information_transfer_cleaning_body_only_leaves_actual_sensitive_metadata : (
And
  (@Eq (List CWE.InformationTransferRuntime.Snapshot)
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.incomplete
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).snapshots
    (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.partialSnapshot
      (@List.nil CWE.InformationTransferRuntime.Snapshot)))
  (And
    (Not
      (@Membership.mem Nat CWE.InformationExposureRuntime.Content (@List.instMembership Nat)
        CWE.InformationTransferExamples.partialSnapshot.artifact.content (@OfNat.ofNat Nat 700 (instOfNatNat 700))))
    (And
      (@Membership.mem Nat CWE.InformationExposureRuntime.Content (@List.instMembership Nat)
        CWE.InformationTransferExamples.partialSnapshot.artifact.content (@OfNat.ofNat Nat 800 (instOfNatNat 800)))
      (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
        CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
        CWE.InformationTransferRuntime.Receiver
        (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
          (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.incomplete
            CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
            CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        Unit.unit)))
) :=
CWE.InformationTransferExamples.cleaning_body_only_leaves_actual_sensitive_metadata

theorem information_transfer_format_branch_must_clean_json_as_well_as_html : (
And
  (@Eq (List CWE.InformationTransferRuntime.Snapshot)
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.htmlOnly
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.html
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).snapshots
    (@List.cons CWE.InformationTransferRuntime.Snapshot
      (CWE.InformationTransferRuntime.Snapshot.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)) CWE.InformationTransferRuntime.Format.html
        (CWE.InformationExposureRuntime.Artifact.message
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))))
      (@List.nil CWE.InformationTransferRuntime.Snapshot)))
  (And
    (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.htmlOnly
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.html
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
      CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
      CWE.InformationTransferRuntime.Receiver
      (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
        (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.htmlOnly
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit))
) :=
CWE.InformationTransferExamples.format_branch_must_clean_json_as_well_as_html

theorem information_transfer_prepared_sensitive_resource_without_sharing_is_not_212_or_213 : (
let result :=
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
    (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
      CWE.InformationTransferRuntime.Format.json)
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List CWE.InformationTransferRuntime.Capture) result.captures
    (@List.cons CWE.InformationTransferRuntime.Capture CWE.InformationTransferExamples.capture
      (@List.nil CWE.InformationTransferRuntime.Capture)))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
      (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
        (@List.nil CWE.InformationTransferRuntime.Snapshot)))
    (And
      (@Eq (List CWE.InformationTransferRuntime.Share) result.shares (@List.nil CWE.InformationTransferRuntime.Share))
      (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment result)))
) :=
CWE.InformationTransferExamples.prepared_sensitive_resource_without_sharing_is_not_212_or_213

theorem information_transfer_released_for_reuse_is_an_explicit_separate_lifecycle : (
let result :=
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
    (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.retired
      CWE.InformationTransferRuntime.Format.json)
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.releasedResource))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Capture) result.captures
      (@List.nil CWE.InformationTransferRuntime.Capture))
    (And
      (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
        (@List.nil CWE.InformationTransferRuntime.Snapshot))
      (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment result)))
) :=
CWE.InformationTransferExamples.released_for_reuse_is_an_explicit_separate_lifecycle

theorem information_transfer_stakeholder_sensitive_and_actor_authorized_are_independent : (
And
  (@CWE.ExposureDueToIncompatiblePolicies Unit CWE.InformationTransferRuntime.Snapshot Nat
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.policyModel CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.owner true
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@Eq (Option Bool)
      (CWE.InformationTransferRuntime.authorization CWE.InformationTransferExamples.environment
        (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@OfNat.ofNat Nat 700 (instOfNatNat 700)))
      (@some Bool true))
    (Not
      (@CWE.ExposureOfSensitiveInformation Unit CWE.InformationTransferRuntime.Snapshot Nat
        CWE.InformationTransferRuntime.Receiver
        (CWE.InformationTransferRuntime.exposureModel CWE.InformationTransferExamples.environment
          (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
            CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
            CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.owner true
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        Unit.unit)))
) :=
CWE.InformationTransferExamples.stakeholder_sensitive_and_actor_authorized_are_independent

theorem information_transfer_sensitivity_is_by_actual_value_even_in_literal_content : (
And
  (@Eq (Except CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content)
    (CWE.InformationExposureRuntime.construct (@List.nil (Prod Nat Nat))
      ((CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 700 (instOfNatNat 700))).append
        (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 10 (instOfNatNat 10)))))
    (@Except.ok CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content
      (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))))
  (@Eq CWE.InformationExposureRuntime.Content
    (CWE.InformationExposureRuntime.filterContent true
      (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) true)
        (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 10 (instOfNatNat 10)) false)
          (@List.nil (Prod Nat Bool)))))
    (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
) :=
CWE.InformationTransferExamples.sensitivity_is_by_actual_value_even_in_literal_content

theorem information_transfer_developer_denial_is_explicit_and_preserves_prepared_resource : (
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.raw).failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.developerDenied))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Snapshot)
      (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.raw).snapshots
      (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
        (@List.nil CWE.InformationTransferRuntime.Snapshot)))
    (And
      (@Eq (List CWE.InformationTransferRuntime.Share)
        (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.raw).shares
        (@List.nil CWE.InformationTransferRuntime.Share))
      (@Eq (List (Prod Nat (List Nat)))
        (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.raw).outputs
        (@List.nil (Prod Nat (List Nat))))))
) :=
CWE.InformationTransferExamples.developer_denial_is_explicit_and_preserves_prepared_resource

theorem information_transfer_bypassing_developer_denial_is_not_developer_intended_213 : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.bypass).outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
              (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
      (@List.nil (Prod Nat (List Nat)))))
  (Not
    (@CWE.ExposureDueToIncompatiblePolicies Unit CWE.InformationTransferRuntime.Snapshot Nat
      CWE.InformationTransferRuntime.Receiver
      (CWE.InformationTransferRuntime.policyModel CWE.InformationTransferExamples.rejecting
        (CWE.InformationTransferExamples.rejectingOutput CWE.InformationTransferExamples.bypass))
      Unit.unit))
) :=
CWE.InformationTransferExamples.bypassing_developer_denial_is_not_developer_intended_213

theorem information_transfer_unknown_policies_never_default_to_public_or_permission : (
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
        (@some CWE.InformationTransferRuntime.Environment
          (let __src := CWE.InformationTransferExamples.environment;
          CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets (@none (List (Prod Nat Bool)))
            __src.developer __src.authorization __src.access))
        (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
          CWE.InformationTransferRuntime.Format.json)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.InformationTransferRuntime.Failure
      (CWE.InformationTransferRuntime.Failure.body CWE.InformationExposureRuntime.Failure.unknownSensitivity)))
  (And
    (@Eq (Option CWE.InformationTransferRuntime.Failure)
      (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
          (let __src := CWE.InformationTransferExamples.environment;
          CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity
            (@none (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))) __src.authorization
            __src.access)
          (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest false)
          CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest
          (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
            (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
            (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
              CWE.InformationTransferRuntime.Format.json)
            (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))).failure
      (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownDeveloperPolicy))
    (And
      (@Eq (Option CWE.InformationTransferRuntime.Failure)
        (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
            (let __src := CWE.InformationTransferExamples.environment;
            CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity __src.developer
              (@none (List (Prod (Prod Nat Nat) Bool))) __src.access)
            (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
              CWE.InformationTransferRuntime.Audience.guest false)
            CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest
            (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
              (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
              (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
                CWE.InformationTransferRuntime.Format.json)
              (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))).failure
        (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownAuthorization))
      (@Eq (Option CWE.InformationTransferRuntime.Failure)
        (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
            (let __src := CWE.InformationTransferExamples.environment;
            CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity __src.developer
              __src.authorization (@none (List (Prod (Prod Nat Nat) Bool))))
            (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
              CWE.InformationTransferRuntime.Audience.guest false)
            CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest
            (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
              (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
              (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
                CWE.InformationTransferRuntime.Format.json)
              (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))).failure
        (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownAccess))))
) :=
CWE.InformationTransferExamples.unknown_policies_never_default_to_public_or_permission

theorem information_transfer_equal_valued_duplicate_policies_are_errors : (
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
        (@some CWE.InformationTransferRuntime.Environment
          (let __src := CWE.InformationTransferExamples.environment;
          CWE.InformationTransferRuntime.Environment.mk
            (@List.cons (Prod CWE.InformationTransferRuntime.Key CWE.InformationTransferRuntime.Source)
              (@Prod.mk CWE.InformationTransferRuntime.Key CWE.InformationTransferRuntime.Source
                CWE.InformationTransferRuntime.Key.document CWE.InformationTransferExamples.source)
              (@List.cons (Prod CWE.InformationTransferRuntime.Key CWE.InformationTransferRuntime.Source)
                (@Prod.mk CWE.InformationTransferRuntime.Key CWE.InformationTransferRuntime.Source
                  CWE.InformationTransferRuntime.Key.document CWE.InformationTransferExamples.source)
                (@List.nil (Prod CWE.InformationTransferRuntime.Key CWE.InformationTransferRuntime.Source))))
            __src.targets __src.sensitivity __src.developer __src.authorization __src.access))
        (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
          CWE.InformationTransferRuntime.Format.json)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.ambiguousSource))
  (And
    (@Eq (Option CWE.InformationTransferRuntime.Failure)
      (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
          (@some CWE.InformationTransferRuntime.Environment
            (let __src := CWE.InformationTransferExamples.environment;
            CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets
              (@some (List (Prod Nat Bool))
                (@HAppend.hAppend (List (Prod Nat Bool)) (List (Prod Nat Bool)) (List (Prod Nat Bool))
                  (@instHAppendOfAppend (List (Prod Nat Bool)) (@List.instAppend (Prod Nat Bool)))
                  CWE.InformationTransferExamples.policy
                  (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) true)
                    (@List.nil (Prod Nat Bool)))))
              __src.developer __src.authorization __src.access))
          (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
            CWE.InformationTransferRuntime.Format.json)
          (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
      (@some CWE.InformationTransferRuntime.Failure
        (CWE.InformationTransferRuntime.Failure.body CWE.InformationExposureRuntime.Failure.ambiguousSensitivity)))
    (@Eq (Option CWE.InformationTransferRuntime.Failure)
      (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
          (let __src := CWE.InformationTransferExamples.environment;
          CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity
            (@some (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))
              (@HAppend.hAppend (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))
                (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))
                (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))
                (@instHAppendOfAppend (List (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool))
                  (@List.instAppend (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool)))
                CWE.InformationTransferExamples.developer
                (@List.cons (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool)
                  (@Prod.mk (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool
                    (@Prod.mk CWE.InformationTransferRuntime.Receiver Nat
                      (CWE.InformationTransferRuntime.Receiver.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        CWE.InformationTransferExamples.network)
                      (@OfNat.ofNat Nat 700 (instOfNatNat 700)))
                    true)
                  (@List.nil (Prod (Prod CWE.InformationTransferRuntime.Receiver Nat) Bool)))))
            __src.authorization __src.access)
          (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest false)
          CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest
          (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
            (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
            (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
              CWE.InformationTransferRuntime.Format.json)
            (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))).failure
      (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.ambiguousDeveloperDecision)))
) :=
CWE.InformationTransferExamples.equal_valued_duplicate_policies_are_errors

theorem information_transfer_unknown_prepared_target_actor_and_observation_are_errors : (
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
        (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
        (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest false)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownPrepared))
  (And
    (@Eq (Option CWE.InformationTransferRuntime.Failure)
      (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
          CWE.InformationTransferExamples.environment
          (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest false)
          CWE.InformationTransferRuntime.Reference.unknown CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest
          (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
            CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
            CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
      (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownPrepared))
    (And
      (@Eq (Option CWE.InformationTransferRuntime.Failure)
        (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
            CWE.InformationTransferExamples.environment
            (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
              CWE.InformationTransferRuntime.Audience.guest false)
            CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.unknown
            CWE.InformationTransferRuntime.Audience.guest
            (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
              CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
              CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
              (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
        (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownTarget))
      (And
        (@Eq (Option CWE.InformationTransferRuntime.Failure)
          (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
              CWE.InformationTransferExamples.environment
              (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
                CWE.InformationTransferRuntime.Audience.guest false)
              CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
              CWE.InformationTransferRuntime.Audience.unknown
              (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
                CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
                CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
                (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownActor))
        (@Eq (Option CWE.InformationTransferRuntime.Failure)
          (CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
              CWE.InformationTransferExamples.environment
              (let __src :=
                CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
                  CWE.InformationTransferRuntime.Audience.guest false;
              CWE.InformationTransferRuntime.Request.mk __src.occurrence __src.input (@none Bool))
              CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
              CWE.InformationTransferRuntime.Audience.guest
              (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
                CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
                CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
                (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownObservation)))))
) :=
CWE.InformationTransferExamples.unknown_prepared_target_actor_and_observation_are_errors

theorem information_transfer_partial_public_prefix_retains_sensitive_snapshot_without_disclosure : (
let result :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest true
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
    (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
      (@List.nil CWE.InformationTransferRuntime.Snapshot)))
  (And
    (@Eq (List (Prod Nat (List Nat))) result.outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
        (@List.nil (Prod Nat (List Nat)))))
    (And
      (@Eq (List Nat) result.pending
        (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
          (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
            (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat)))))
      (And
        (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.writerFull))
        (And
          (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading)) result.readings
            (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
              (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 91 (instOfNatNat 91))
                  (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                  (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat))))
              (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
          (And (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment result)
            (Not
              (@CWE.ExposureOfSensitiveInformation Unit CWE.InformationTransferRuntime.Snapshot Nat
                CWE.InformationTransferRuntime.Receiver
                (CWE.InformationTransferRuntime.exposureModel CWE.InformationTransferExamples.environment result)
                Unit.unit)))))))
) :=
CWE.InformationTransferExamples.partial_public_prefix_retains_sensitive_snapshot_without_disclosure

theorem information_transfer_partial_secret_prefix_is_already_available_before_writer_failure : (
let result :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest true
    (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)));
And
  (@Eq (List (Prod Nat (List Nat))) result.outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700)) (@List.nil Nat))))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List Nat) result.pending
      (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
        (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))
    (And
      (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
        (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.writerFull))
      (And
        (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
          CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment result) Unit.unit)
        (@CWE.ExposureDueToIncompatiblePolicies Unit CWE.InformationTransferRuntime.Snapshot Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.policyModel CWE.InformationTransferExamples.environment result) Unit.unit))))
) :=
CWE.InformationTransferExamples.partial_secret_prefix_is_already_available_before_writer_failure

theorem information_transfer_unknown_writer_keeps_complete_prepared_resource_and_pending_content : (
let result :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false (@none Nat);
And
  (@Eq (List CWE.InformationTransferRuntime.Capture) result.captures
    (@List.cons CWE.InformationTransferRuntime.Capture CWE.InformationTransferExamples.capture
      (@List.nil CWE.InformationTransferRuntime.Capture)))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
      (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
        (@List.nil CWE.InformationTransferRuntime.Snapshot)))
    (And
      (@Eq (List (Prod Nat (List Nat))) result.outputs
        (@List.cons (Prod Nat (List Nat))
          (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat))
          (@List.nil (Prod Nat (List Nat)))))
      (And
        (@Eq (List Nat) result.pending
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
            (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
              (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
                (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
        (And
          (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
            (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownWriter))
          (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment result)))))
) :=
CWE.InformationTransferExamples.unknown_writer_keeps_complete_prepared_resource_and_pending_content

theorem information_transfer_later_error_retains_prior_snapshots_actual_outputs_and_trace : (
let prior :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
    (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
let item :=
  CWE.InformationTransferRuntime.Request.mk (@OfNat.ofNat Nat 999 (instOfNatNat 999))
    (@some CWE.InformationTransferRuntime.Input
      (CWE.InformationTransferRuntime.Input.prepare CWE.InformationTransferRuntime.Key.unknown
        CWE.InformationTransferRuntime.Format.json))
    (@some Bool false);
let result :=
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment) item prior;
And (@Eq (List CWE.InformationTransferRuntime.Capture) result.captures prior.captures)
  (And (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots prior.snapshots)
    (And (@Eq (List (Prod Nat (List Nat))) result.outputs prior.outputs)
      (And
        (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownSource))
        (@Eq (List CWE.InformationTransferRuntime.Trace) result.trace
          (@HAppend.hAppend (List CWE.InformationTransferRuntime.Trace) (List CWE.InformationTransferRuntime.Trace)
            (List CWE.InformationTransferRuntime.Trace)
            (@instHAppendOfAppend (List CWE.InformationTransferRuntime.Trace)
              (@List.instAppend CWE.InformationTransferRuntime.Trace))
            prior.trace
            (@List.cons CWE.InformationTransferRuntime.Trace
              (CWE.InformationTransferRuntime.Trace.attempt (@OfNat.ofNat Nat 999 (instOfNatNat 999)) item.input)
              (@List.cons CWE.InformationTransferRuntime.Trace
                (CWE.InformationTransferRuntime.Trace.error CWE.InformationTransferRuntime.Failure.unknownSource)
                (@List.nil CWE.InformationTransferRuntime.Trace))))))))
) :=
CWE.InformationTransferExamples.later_error_retains_prior_snapshots_actual_outputs_and_trace

theorem information_transfer_every_fresh_execution_appends_exact_audit : (
∀
  (operation : CWE.InformationTransferRuntime.Operation) (available : Option CWE.InformationTransferRuntime.Environment)
  (item : CWE.InformationTransferRuntime.Request) (state : CWE.InformationTransferRuntime.Machine)
  (history : List CWE.InformationTransferRuntime.Audit),
  @Eq (Option CWE.InformationTransferRuntime.Failure) state.failure (@none CWE.InformationTransferRuntime.Failure) →
    @Eq (Prod CWE.InformationTransferRuntime.Machine (List CWE.InformationTransferRuntime.Audit))
      (CWE.InformationTransferRuntime.execute operation available item state history)
      (@Prod.mk CWE.InformationTransferRuntime.Machine (List CWE.InformationTransferRuntime.Audit)
        (operation available item state)
        (@HAppend.hAppend (List CWE.InformationTransferRuntime.Audit) (List CWE.InformationTransferRuntime.Audit)
          (List CWE.InformationTransferRuntime.Audit)
          (@instHAppendOfAppend (List CWE.InformationTransferRuntime.Audit)
            (@List.instAppend CWE.InformationTransferRuntime.Audit))
          history
          (@List.cons CWE.InformationTransferRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.InformationTransferRuntime.Summary item.occurrence
              (CWE.InformationTransferRuntime.summary (operation available item state)))
            (@List.nil CWE.InformationTransferRuntime.Audit))))
) :=
CWE.InformationTransferExamples.every_fresh_execution_appends_exact_audit

theorem information_transfer_first_failure_partial_state_and_history_are_stable : (
∀
  (program : CWE.InformationTransferRuntime.Program) (available : Option CWE.InformationTransferRuntime.Environment)
  (requests : List CWE.InformationTransferRuntime.Request) (item : CWE.InformationTransferRuntime.Request)
  (state : CWE.InformationTransferRuntime.Machine) (reason : CWE.InformationTransferRuntime.Failure)
  (history : List CWE.InformationTransferRuntime.Audit),
  @Eq (Option CWE.InformationTransferRuntime.Failure) state.failure
      (@some CWE.InformationTransferRuntime.Failure reason) →
    And
      (@Eq CWE.InformationTransferRuntime.Machine (CWE.InformationTransferRuntime.evaluate program available item state)
        state)
      (And
        (@Eq CWE.InformationTransferRuntime.Machine
          (CWE.InformationTransferRuntime.run (CWE.InformationTransferRuntime.evaluate program) available requests
            state)
          state)
        (@Eq (Prod CWE.InformationTransferRuntime.Machine (List CWE.InformationTransferRuntime.Audit))
          (CWE.InformationTransferRuntime.execute (CWE.InformationTransferRuntime.evaluate program) available item state
            history)
          (@Prod.mk CWE.InformationTransferRuntime.Machine (List CWE.InformationTransferRuntime.Audit) state history)))
) :=
CWE.InformationTransferExamples.first_failure_partial_state_and_history_are_stable

theorem information_transfer_claimed_clean_flag_cannot_remove_actual_secret : (
let claimed :=
  let __src :=
    CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
  CWE.InformationTransferRuntime.Machine.mk __src.captures __src.snapshots __src.shares __src.outputs __src.readings
    __src.remainingCells __src.pending __src.failure __src.trace
    (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 0 (instOfNatNat 0)) true)
      (@List.nil (Prod Nat Bool)));
@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
  CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
  CWE.InformationTransferRuntime.Receiver
  (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment claimed) Unit.unit
) :=
CWE.InformationTransferExamples.claimed_clean_flag_cannot_remove_actual_secret

theorem information_transfer_source_rewritten_policy_cannot_change_original_host_sensitivity : (
let rewritten :=
  let __src := CWE.InformationTransferExamples.environment;
  CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets
    (@some (List (Prod Nat Bool))
      (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 10 (instOfNatNat 10)) false)
        (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 20 (instOfNatNat 20)) false)
          (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) false)
            (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 800 (instOfNatNat 800)) false)
              (@List.nil (Prod Nat Bool)))))))
    __src.developer __src.authorization __src.access;
let result :=
  CWE.InformationTransferRuntime.run (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe)
    (@some CWE.InformationTransferRuntime.Environment rewritten)
    (@List.cons CWE.InformationTransferRuntime.Request
      (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
        CWE.InformationTransferRuntime.Format.json)
      (@List.cons CWE.InformationTransferRuntime.Request
        (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest false)
        (@List.nil CWE.InformationTransferRuntime.Request)))
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq CWE.InformationTransferRuntime.Machine result
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
    CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment result) Unit.unit)
) :=
CWE.InformationTransferExamples.source_rewritten_policy_cannot_change_original_host_sensitivity

theorem information_transfer_unknown_metadata_sensitivity_keeps_actual_original_capture : (
let result :=
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
    (@some CWE.InformationTransferRuntime.Environment
      (let __src := CWE.InformationTransferExamples.environment;
      CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets
        (@some (List (Prod Nat Bool))
          (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 10 (instOfNatNat 10)) false)
            (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) true)
              (@List.nil (Prod Nat Bool)))))
        __src.developer __src.authorization __src.access))
    (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
      CWE.InformationTransferRuntime.Format.json)
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List CWE.InformationTransferRuntime.Capture) result.captures
    (@List.cons CWE.InformationTransferRuntime.Capture CWE.InformationTransferExamples.capture
      (@List.nil CWE.InformationTransferRuntime.Capture)))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
      (@List.nil CWE.InformationTransferRuntime.Snapshot))
    (And
      (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
        (@some CWE.InformationTransferRuntime.Failure
          (CWE.InformationTransferRuntime.Failure.metadata CWE.InformationExposureRuntime.Failure.unknownSensitivity)))
      (@Eq (List CWE.InformationTransferRuntime.Trace) result.trace
        (@List.cons CWE.InformationTransferRuntime.Trace
          (CWE.InformationTransferRuntime.Trace.attempt (@OfNat.ofNat Nat 212 (instOfNatNat 212))
            (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
                CWE.InformationTransferRuntime.Format.json).input)
          (@List.cons CWE.InformationTransferRuntime.Trace
            (CWE.InformationTransferRuntime.Trace.captured CWE.InformationTransferExamples.capture)
            (@List.cons CWE.InformationTransferRuntime.Trace
              (CWE.InformationTransferRuntime.Trace.error
                (CWE.InformationTransferRuntime.Failure.metadata
                  CWE.InformationExposureRuntime.Failure.unknownSensitivity))
              (@List.nil CWE.InformationTransferRuntime.Trace)))))))
) :=
CWE.InformationTransferExamples.unknown_metadata_sensitivity_keeps_actual_original_capture

theorem information_transfer_secondary_error_is_logged_without_replacing_first_failure : (
let prior :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest true
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
let result := CWE.InformationTransferRuntime.fail prior CWE.InformationTransferRuntime.Failure.unknownAccess;
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.writerFull))
  (And (@Eq (List (Prod Nat (List Nat))) result.outputs prior.outputs)
    (And (@Eq (List Nat) result.pending prior.pending)
      (@Eq (List CWE.InformationTransferRuntime.Trace) result.trace
        (@HAppend.hAppend (List CWE.InformationTransferRuntime.Trace) (List CWE.InformationTransferRuntime.Trace)
          (List CWE.InformationTransferRuntime.Trace)
          (@instHAppendOfAppend (List CWE.InformationTransferRuntime.Trace)
            (@List.instAppend CWE.InformationTransferRuntime.Trace))
          prior.trace
          (@List.cons CWE.InformationTransferRuntime.Trace
            (CWE.InformationTransferRuntime.Trace.error CWE.InformationTransferRuntime.Failure.unknownAccess)
            (@List.nil CWE.InformationTransferRuntime.Trace))))))
) :=
CWE.InformationTransferExamples.secondary_error_is_logged_without_replacing_first_failure

theorem information_transfer_stored_sensitive_content_without_target_access_is_not_available : (
let result :=
  CWE.InformationTransferRuntime.run (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw)
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.deniedEnvironment)
    (@List.cons CWE.InformationTransferRuntime.Request
      (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
        CWE.InformationTransferRuntime.Format.json)
      (@List.cons CWE.InformationTransferRuntime.Request
        (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.archive
          CWE.InformationTransferRuntime.Audience.guest true)
        (@List.nil CWE.InformationTransferRuntime.Request)))
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List (Prod Nat (List Nat))) result.outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
              (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading)) result.readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.InformationExposureRuntime.Reading.denied)
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (And (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.deniedEnvironment result)
      (Not
        (@CWE.ExposureOfSensitiveInformation Unit CWE.InformationTransferRuntime.Snapshot Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.exposureModel CWE.InformationTransferExamples.deniedEnvironment result)
          Unit.unit))))
) :=
CWE.InformationTransferExamples.stored_sensitive_content_without_target_access_is_not_available

theorem information_transfer_deny_all_cannot_prove_legitimate_sharing : (
And
  (CWE.InformationTransferRuntime.Safe CWE.InformationTransferExamples.environment
    (CWE.InformationTransferRuntime.run CWE.InformationTransferExamples.deny
      (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
      (@List.cons CWE.InformationTransferRuntime.Request
        (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
          CWE.InformationTransferRuntime.Format.json)
        (@List.cons CWE.InformationTransferRuntime.Request
          (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
            CWE.InformationTransferRuntime.Audience.guest false)
          (@List.nil CWE.InformationTransferRuntime.Request)))
      (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))))
  (And
    (@Eq (List (Prod Nat (List Nat)))
      (CWE.InformationTransferRuntime.run CWE.InformationTransferExamples.deny
          (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
          (@List.cons CWE.InformationTransferRuntime.Request
            (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
              CWE.InformationTransferRuntime.Format.json)
            (@List.cons CWE.InformationTransferRuntime.Request
              (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
                CWE.InformationTransferRuntime.Audience.guest false)
              (@List.nil CWE.InformationTransferRuntime.Request)))
          (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).outputs
      (@List.nil (Prod Nat (List Nat))))
    (@Eq (List (Prod Nat (List Nat)))
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferRuntime.safe
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat))))
        (@List.nil (Prod Nat (List Nat))))))
) :=
CWE.InformationTransferExamples.deny_all_cannot_prove_legitimate_sharing

theorem information_transfer_explicit_unknown_environment_and_input_are_errors : (
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
        (@none CWE.InformationTransferRuntime.Environment)
        (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
          CWE.InformationTransferRuntime.Format.json)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownEnvironment))
  (@Eq (Option CWE.InformationTransferRuntime.Failure)
    (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
        (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
        (let __src :=
          CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
            CWE.InformationTransferRuntime.Format.json;
        CWE.InformationTransferRuntime.Request.mk __src.occurrence (@none CWE.InformationTransferRuntime.Input)
          __src.observation)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownInput))
) :=
CWE.InformationTransferExamples.explicit_unknown_environment_and_input_are_errors

theorem information_transfer_every_raw_input_has_explicit_phase_behavior : (
@Eq Bool
  (@List.all CWE.InformationTransferRuntime.Input CWE.InformationTransferExamples.inputs fun input =>
    let before :=
      CWE.InformationTransferExamples.every_raw_input_has_explicit_phase_behavior.match_1
        (fun input => CWE.InformationTransferRuntime.Machine) input
        (fun reference target audience =>
          CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
            (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
            (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
              CWE.InformationTransferRuntime.Format.json)
            (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        fun x => CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
    let result :=
      CWE.InformationTransferRuntime.evaluate CWE.InformationTransferRuntime.safe
        (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
        (CWE.InformationTransferRuntime.Request.mk (@OfNat.ofNat Nat 214 (instOfNatNat 214))
          (@some CWE.InformationTransferRuntime.Input input) (@some Bool false))
        before;
    CWE.InformationTransferExamples.every_raw_input_has_explicit_phase_behavior.match_2 (fun input => Bool) input
      (fun format =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownSource))
      (fun format =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.releasedResource))
      (fun key =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownFormat))
      (fun target audience =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownPrepared))
      (fun audience =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownTarget))
      (fun target =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownActor))
      (fun _ =>
        @BEq.beq (Option CWE.InformationTransferRuntime.Failure)
          (@Option.instBEq CWE.InformationTransferRuntime.Failure
            (@instBEqOfDecidableEq CWE.InformationTransferRuntime.Failure
              CWE.InformationTransferRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unsupported))
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.InformationTransferRuntime.Failure result.failure) fun _ =>
      @Option.isNone CWE.InformationTransferRuntime.Failure result.failure)
  true
) :=
CWE.InformationTransferExamples.every_raw_input_has_explicit_phase_behavior

theorem information_transfer_actual_delivered_sensitive_prefix_is_201_without_read : (
And
  (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.InformationExposureRuntime.Reading.notRequested)
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
) :=
CWE.InformationTransferExamples.actual_delivered_sensitive_prefix_is_201_without_read

theorem information_transfer_public_delivered_prefix_before_secret_is_not_201 : (
let result :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
    (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
      (@List.nil CWE.InformationTransferRuntime.Snapshot)))
  (And
    (@Eq (List (Prod Nat (List Nat))) result.outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
        (@List.nil (Prod Nat (List Nat)))))
    (And
      (@Eq (List Nat) result.pending
        (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
          (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
            (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat)))))
      (Not
        (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment result) Unit.unit))))
) :=
CWE.InformationTransferExamples.public_delivered_prefix_before_secret_is_not_201

theorem information_transfer_partial_sensitive_delivery_already_establishes_201 : (
let result :=
  CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
    CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
    CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
    (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)));
And
  (@Eq (List (Prod Nat (List Nat))) result.outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700)) (@List.nil Nat))))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List Nat) result.pending
      (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
        (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))
    (And
      (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
        (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.writerFull))
      (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
        CWE.InformationTransferRuntime.Receiver
        (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment result) Unit.unit)))
) :=
CWE.InformationTransferExamples.partial_sensitive_delivery_already_establishes_201

theorem information_transfer_actual_storage_and_page_sharing_are_not_transmission : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.archive CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
              (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List (Prod Nat (List Nat)))
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.page CWE.InformationTransferRuntime.Audience.guest false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
            (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
              (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
                (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
        (@List.nil (Prod Nat (List Nat)))))
    (And
      (Not
        (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment
            (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
              CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
              CWE.InformationTransferRuntime.TargetKey.archive CWE.InformationTransferRuntime.Audience.guest false
              (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
          Unit.unit))
      (Not
        (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
          CWE.InformationTransferRuntime.Receiver
          (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment
            (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
              CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
              CWE.InformationTransferRuntime.TargetKey.page CWE.InformationTransferRuntime.Audience.guest false
              (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
          Unit.unit))))
) :=
CWE.InformationTransferExamples.actual_storage_and_page_sharing_are_not_transmission

theorem information_transfer_active_storage_and_sharing_can_still_have_improper_removal : (
And
  (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
    CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.archive CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (@CWE.ImproperRemovalBeforeStorageOrTransfer Unit CWE.InformationTransferRuntime.Capture
    CWE.InformationTransferRuntime.Snapshot Nat CWE.InformationTransferRuntime.Target
    CWE.InformationTransferRuntime.Receiver
    (CWE.InformationTransferRuntime.removalModel CWE.InformationTransferExamples.environment
      (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.page CWE.InformationTransferRuntime.Audience.guest false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
) :=
CWE.InformationTransferExamples.active_storage_and_sharing_can_still_have_improper_removal

theorem information_transfer_reachable_recipient_is_independent_of_information_authorization : (
And
  (@Eq (Option Bool)
    (CWE.InformationTransferRuntime.accessAuthorization CWE.InformationTransferExamples.environment
      (CWE.InformationTransferRuntime.Receiver.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        CWE.InformationTransferExamples.network))
    (@some Bool true))
  (And
    (@Eq (Option Bool)
      (CWE.InformationTransferRuntime.authorization CWE.InformationTransferExamples.environment
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 700 (instOfNatNat 700)))
      (@some Bool false))
    (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
      CWE.InformationTransferRuntime.Receiver
      (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment
        (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit))
) :=
CWE.InformationTransferExamples.reachable_recipient_is_independent_of_information_authorization

theorem information_transfer_authorized_recipient_can_receive_sensitive_data_without_201 : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
        CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
        CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.owner false
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700))
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
              (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat))))))
      (@List.nil (Prod Nat (List Nat)))))
  (Not
    (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
      CWE.InformationTransferRuntime.Receiver
      (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.environment
        (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
          CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
          CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.owner false
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit))
) :=
CWE.InformationTransferExamples.authorized_recipient_can_receive_sensitive_data_without_201

theorem information_transfer_refused_network_route_keeps_prepared_state_without_delivery : (
let result :=
  CWE.InformationTransferRuntime.run (CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw)
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.deniedEnvironment)
    (@List.cons CWE.InformationTransferRuntime.Request
      (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
        CWE.InformationTransferRuntime.Format.json)
      (@List.cons CWE.InformationTransferRuntime.Request
        (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest false)
        (@List.nil CWE.InformationTransferRuntime.Request)))
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List CWE.InformationTransferRuntime.Snapshot) result.snapshots
    (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
      (@List.nil CWE.InformationTransferRuntime.Snapshot)))
  (And (@Eq (List CWE.InformationTransferRuntime.Share) result.shares (@List.nil CWE.InformationTransferRuntime.Share))
    (And (@Eq (List (Prod Nat (List Nat))) result.outputs (@List.nil (Prod Nat (List Nat))))
      (And
        (@Eq (Option CWE.InformationTransferRuntime.Failure) result.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.recipientUnavailable))
        (Not
          (@CWE.SensitiveInformationInSentData Unit (Prod CWE.InformationTransferRuntime.Share (List Nat)) Nat
            CWE.InformationTransferRuntime.Receiver
            (CWE.InformationTransferRuntime.sentModel CWE.InformationTransferExamples.deniedEnvironment result)
            Unit.unit)))))
) :=
CWE.InformationTransferExamples.refused_network_route_keeps_prepared_state_without_delivery

theorem information_transfer_unknown_or_ambiguous_route_never_delivers : (
let prepared :=
  CWE.InformationTransferRuntime.evaluate CWE.InformationTransferExamples.raw
    (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
    (CWE.InformationTransferExamples.prepareRequest CWE.InformationTransferRuntime.Key.document
      CWE.InformationTransferRuntime.Format.json)
    (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
let missing :=
  CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
    (let __src := CWE.InformationTransferExamples.environment;
    CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity __src.developer
      __src.authorization (@some (List (Prod (Prod Nat Nat) Bool)) (@List.nil (Prod (Prod Nat Nat) Bool))))
    (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
      CWE.InformationTransferRuntime.Audience.guest false)
    CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
    CWE.InformationTransferRuntime.Audience.guest prepared;
let duplicate :=
  CWE.InformationTransferRuntime.share CWE.InformationTransferExamples.raw
    (let __src := CWE.InformationTransferExamples.environment;
    CWE.InformationTransferRuntime.Environment.mk __src.sources __src.targets __src.sensitivity __src.developer
      __src.authorization
      (@some (List (Prod (Prod Nat Nat) Bool))
        (@HAppend.hAppend (List (Prod (Prod Nat Nat) Bool)) (List (Prod (Prod Nat Nat) Bool))
          (List (Prod (Prod Nat Nat) Bool))
          (@instHAppendOfAppend (List (Prod (Prod Nat Nat) Bool)) (@List.instAppend (Prod (Prod Nat Nat) Bool)))
          CWE.InformationTransferExamples.access
          (@List.cons (Prod (Prod Nat Nat) Bool)
            (@Prod.mk (Prod Nat Nat) Bool
              (@Prod.mk Nat Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 91 (instOfNatNat 91))) true)
            (@List.nil (Prod (Prod Nat Nat) Bool))))))
    (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
      CWE.InformationTransferRuntime.Audience.guest false)
    CWE.InformationTransferRuntime.Reference.latest CWE.InformationTransferRuntime.TargetKey.network
    CWE.InformationTransferRuntime.Audience.guest prepared;
And
  (@Eq (Option CWE.InformationTransferRuntime.Failure) missing.failure
    (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.unknownAccessDecision))
  (And
    (@Eq (List CWE.InformationTransferRuntime.Snapshot) missing.snapshots
      (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
        (@List.nil CWE.InformationTransferRuntime.Snapshot)))
    (And (@Eq (List (Prod Nat (List Nat))) missing.outputs (@List.nil (Prod Nat (List Nat))))
      (And
        (@Eq (Option CWE.InformationTransferRuntime.Failure) duplicate.failure
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.ambiguousAccessDecision))
        (And
          (@Eq (List CWE.InformationTransferRuntime.Snapshot) duplicate.snapshots
            (@List.cons CWE.InformationTransferRuntime.Snapshot CWE.InformationTransferExamples.rawSnapshot
              (@List.nil CWE.InformationTransferRuntime.Snapshot)))
          (@Eq (List (Prod Nat (List Nat))) duplicate.outputs (@List.nil (Prod Nat (List Nat))))))))
) :=
CWE.InformationTransferExamples.unknown_or_ambiguous_route_never_delivers

theorem information_transfer_audit_keeps_every_ordered_redacted_event_and_secondary_error : (
let result :=
  CWE.InformationTransferRuntime.fail
    (CWE.InformationTransferExamples.workflow CWE.InformationTransferExamples.raw
      CWE.InformationTransferRuntime.Key.document CWE.InformationTransferRuntime.Format.json
      CWE.InformationTransferRuntime.TargetKey.network CWE.InformationTransferRuntime.Audience.guest true
      (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
    CWE.InformationTransferRuntime.Failure.unknownAccess;
let expected :=
  @List.cons CWE.InformationTransferRuntime.SummaryEvent CWE.InformationTransferRuntime.SummaryEvent.attempt
    (@List.cons CWE.InformationTransferRuntime.SummaryEvent
      (CWE.InformationTransferRuntime.SummaryEvent.captured (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
      (@List.cons CWE.InformationTransferRuntime.SummaryEvent
        (CWE.InformationTransferRuntime.SummaryEvent.prepared (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
        (@List.cons CWE.InformationTransferRuntime.SummaryEvent CWE.InformationTransferRuntime.SummaryEvent.attempt
          (@List.cons CWE.InformationTransferRuntime.SummaryEvent
            (CWE.InformationTransferRuntime.SummaryEvent.shared CWE.InformationTransferRuntime.Kind.transfer
              (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
            (@List.cons CWE.InformationTransferRuntime.SummaryEvent CWE.InformationTransferRuntime.SummaryEvent.written
              (@List.cons CWE.InformationTransferRuntime.SummaryEvent
                (CWE.InformationTransferRuntime.SummaryEvent.error CWE.InformationTransferRuntime.Failure.writerFull)
                (@List.cons CWE.InformationTransferRuntime.SummaryEvent
                  (CWE.InformationTransferRuntime.SummaryEvent.observed
                    (CWE.InformationTransferRuntime.ReadSummary.obtained (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
                  (@List.cons CWE.InformationTransferRuntime.SummaryEvent
                    (CWE.InformationTransferRuntime.SummaryEvent.error
                      CWE.InformationTransferRuntime.Failure.unknownAccess)
                    (@List.nil CWE.InformationTransferRuntime.SummaryEvent)))))))));
And
  (@Eq (List CWE.InformationTransferRuntime.SummaryEvent) (CWE.InformationTransferRuntime.summary result).trace
    expected)
  (@Eq (List CWE.InformationTransferRuntime.Audit)
    (@Prod.snd CWE.InformationTransferRuntime.Machine (List CWE.InformationTransferRuntime.Audit)
      (CWE.InformationTransferRuntime.execute (fun x x x => result)
        (@some CWE.InformationTransferRuntime.Environment CWE.InformationTransferExamples.environment)
        (CWE.InformationTransferExamples.shareRequest CWE.InformationTransferRuntime.TargetKey.network
          CWE.InformationTransferRuntime.Audience.guest false)
        (CWE.InformationTransferRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))
        (@List.nil CWE.InformationTransferRuntime.Audit)))
    (@List.cons CWE.InformationTransferRuntime.Audit
      (@CWE.AuditedEvaluation.Audit.mk CWE.InformationTransferRuntime.Summary (@OfNat.ofNat Nat 213 (instOfNatNat 213))
        (CWE.InformationTransferRuntime.Summary.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 3 (instOfNatNat 3))
          (@some CWE.InformationTransferRuntime.Failure CWE.InformationTransferRuntime.Failure.writerFull) expected))
      (@List.nil CWE.InformationTransferRuntime.Audit)))
) :=
CWE.InformationTransferExamples.audit_keeps_every_ordered_redacted_event_and_secondary_error

end VulnologyTests.Proofs.InformationTransferExamples
