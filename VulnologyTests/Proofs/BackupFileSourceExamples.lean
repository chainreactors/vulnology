import VulnologyExamples.BackupFileSourceExamples

namespace VulnologyTests.Proofs.BackupFileSourceExamples

theorem backup_file_actual_copy_and_source_protection : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileExamples.exposed.result.state.store CWE.BackupFileExamples.publicAfter)
  (And (@Eq Nat CWE.BackupFileExamples.exposed.result.state.version (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (And
      (@Eq Nat (@List.length CWE.BackupFileRuntime.CopyReceipt CWE.BackupFileExamples.exposed.result.state.copies)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
      (And
        (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileExamples.exposed.result.state.failure
          (@some CWE.BackupFileRuntime.Failure
            (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.sourceProtected)))
        (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileExamples.exposed.result.state.pending
          (@List.nil CWE.BackupFileRuntime.Input)))))
) :=
CWE.BackupFileExamples.actual_copy_and_source_protection

theorem backup_file_listable_but_unreadable_backup_has_literal_exposure : (
@Exists
  (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    Nat)
  fun model =>
  And
    (@Eq
      (Prod
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic))
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileExamples.exposed CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic))
      (@Prod.mk
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic)
        (@Except.ok CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat)
          model)
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (@CWE.ExposureOfBackupFile Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
      CWE.BackupFileRuntime.Resource Nat model (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.BackupFileExamples.listable_but_unreadable_backup_has_literal_exposure

theorem backup_file_private_destination_retains_real_backup : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileExamples.privateBackup.result.state.store
    CWE.BackupFileExamples.privateAfter)
  (And (@Eq Nat CWE.BackupFileExamples.privateBackup.result.state.version (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (And
      (@Eq Nat (@List.length CWE.BackupFileRuntime.CopyReceipt CWE.BackupFileExamples.privateBackup.result.state.copies)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
      (And
        (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileExamples.privateBackup.result.state.failure
          (@some CWE.BackupFileRuntime.Failure
            (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.denied)))
        (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileExamples.privateBackup.result.state.pending
          (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.reading
            (@List.nil CWE.BackupFileRuntime.Input))))))
) :=
CWE.BackupFileExamples.private_destination_retains_real_backup

theorem backup_file_private_known_directory_denial_has_no_literal_witness : (
@Exists
  (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    Nat)
  fun model =>
  And
    (@Eq
      (Prod
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic))
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileExamples.privateBackup CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic))
      (@Prod.mk
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic)
        (@Except.ok CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat)
          model)
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (Not
      (@CWE.ExposureOfBackupFile Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
        CWE.BackupFileRuntime.Resource Nat model (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.BackupFileExamples.private_known_directory_denial_has_no_literal_witness

theorem backup_file_metadata_failure_preserves_committed_copy_and_suffix : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileExamples.missingIntent.result.state.store
    CWE.BackupFileExamples.publicAfter)
  (And (@Eq Nat CWE.BackupFileExamples.missingIntent.result.state.version (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (And
      (@Eq Nat (@List.length CWE.BackupFileRuntime.CopyReceipt CWE.BackupFileExamples.missingIntent.result.state.copies)
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
      (And
        (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileExamples.missingIntent.result.state.failure
          (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.unknownContainerIntent))
        (And
          (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileExamples.missingIntent.result.state.pending
            (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.reading
              (@List.nil CWE.BackupFileRuntime.Input)))
          (@Eq (List CWE.BackupFileRuntime.SummaryEvent)
            (CWE.BackupFileRuntime.summary CWE.BackupFileExamples.missingIntent.result.state).trace
            (@List.cons CWE.BackupFileRuntime.SummaryEvent CWE.BackupFileRuntime.SummaryEvent.attempt
              (@List.cons CWE.BackupFileRuntime.SummaryEvent
                (CWE.BackupFileRuntime.SummaryEvent.stage CWE.BackupFileRuntime.InputKind.copy)
                (@List.cons CWE.BackupFileRuntime.SummaryEvent
                  (CWE.BackupFileRuntime.SummaryEvent.sourceRead CWE.BackupFileRuntime.SummaryAccess.obtained)
                  (@List.cons CWE.BackupFileRuntime.SummaryEvent CWE.BackupFileRuntime.SummaryEvent.copyCommitted
                    (@List.cons CWE.BackupFileRuntime.SummaryEvent CWE.BackupFileRuntime.SummaryEvent.copyReady
                      (@List.cons CWE.BackupFileRuntime.SummaryEvent
                        (CWE.BackupFileRuntime.SummaryEvent.completed CWE.BackupFileRuntime.InputKind.copy)
                        (@List.cons CWE.BackupFileRuntime.SummaryEvent
                          (CWE.BackupFileRuntime.SummaryEvent.stage CWE.BackupFileRuntime.InputKind.list)
                          (@List.cons CWE.BackupFileRuntime.SummaryEvent
                            (CWE.BackupFileRuntime.SummaryEvent.error
                              CWE.BackupFileRuntime.Failure.unknownContainerIntent)
                            (@List.nil CWE.BackupFileRuntime.SummaryEvent))))))))))))))
) :=
CWE.BackupFileExamples.metadata_failure_preserves_committed_copy_and_suffix

theorem backup_file_missing_inspection_is_logged_and_never_fabricated : (
@Eq (List CWE.BackupFileRuntime.Diagnostic)
  (@Prod.snd
    (Except CWE.BackupFileRuntime.Failure
      (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
        CWE.BackupFileRuntime.Resource Nat))
    (List CWE.BackupFileRuntime.Diagnostic)
    (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileExamples.missingIntent CWE.BackupFileExamples.key
      (@List.nil CWE.BackupFileRuntime.Diagnostic)))
  (@List.cons CWE.BackupFileRuntime.Diagnostic
    (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.literal CWE.BackupFileExamples.key
      CWE.BackupFileRuntime.Failure.notDirectoryObservation)
    (@List.nil CWE.BackupFileRuntime.Diagnostic))
) :=
CWE.BackupFileExamples.missing_inspection_is_logged_and_never_fabricated

theorem backup_file_archive_is_explicitly_unsupported_without_copy : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileExamples.archived.result.state.store CWE.BackupFileExamples.before)
  (And (@Eq Nat CWE.BackupFileExamples.archived.result.state.version (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
    (And
      (@Eq (List CWE.BackupFileRuntime.CopyReceipt) CWE.BackupFileExamples.archived.result.state.copies
        (@List.nil CWE.BackupFileRuntime.CopyReceipt))
      (And
        (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileExamples.archived.result.state.failure
          (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.unsupportedArchive))
        (And
          (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileExamples.archived.result.state.pending
            (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.listing
              (@List.nil CWE.BackupFileRuntime.Input)))
          (@Eq (List CWE.BackupFileRuntime.SummaryEvent)
            (CWE.BackupFileRuntime.summary CWE.BackupFileExamples.archived.result.state).trace
            (@List.cons CWE.BackupFileRuntime.SummaryEvent CWE.BackupFileRuntime.SummaryEvent.attempt
              (@List.cons CWE.BackupFileRuntime.SummaryEvent
                (CWE.BackupFileRuntime.SummaryEvent.stage CWE.BackupFileRuntime.InputKind.copy)
                (@List.cons CWE.BackupFileRuntime.SummaryEvent
                  (CWE.BackupFileRuntime.SummaryEvent.error CWE.BackupFileRuntime.Failure.unsupportedArchive)
                  (@List.nil CWE.BackupFileRuntime.SummaryEvent)))))))))
) :=
CWE.BackupFileExamples.archive_is_explicitly_unsupported_without_copy

theorem backup_file_stale_reference_preserves_both_copies : (
And
  (@Eq Nat CWE.BackupFileExamples.stale.result.state.version (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
  (And
    (@Eq Nat (@List.length CWE.BackupFileRuntime.CopyReceipt CWE.BackupFileExamples.stale.result.state.copies)
      (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
    (And
      (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileExamples.stale.result.state.store
        (@HAppend.hAppend CWE.BackupFileRuntime.Store (List CWE.FileInformationRuntime.Node) CWE.BackupFileRuntime.Store
          (@instHAppendOfAppend CWE.BackupFileRuntime.Store (@List.instAppend CWE.FileInformationRuntime.Node))
          CWE.BackupFileExamples.publicAfter
          (@List.cons CWE.FileInformationRuntime.Node
            (CWE.FileInformationRuntime.Node.mk (@OfNat.ofNat Nat 31 (instOfNatNat 31))
              (@some Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))) (@OfNat.ofNat Nat 10 (instOfNatNat 10))
              CWE.BackupFileExamples.originalBody)
            (@List.nil CWE.FileInformationRuntime.Node))))
      (And
        (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileExamples.stale.result.state.failure
          (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.staleReference))
        (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileExamples.stale.result.state.pending
          (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.reading
            (@List.nil CWE.BackupFileRuntime.Input))))))
) :=
CWE.BackupFileExamples.stale_reference_preserves_both_copies

theorem backup_file_later_authorization_does_not_rewrite_original_observation : (
@Exists
  (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    Nat)
  fun original =>
  @Exists
    (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
      CWE.BackupFileRuntime.Resource Nat)
    fun later =>
    And
      (@Eq
        (Prod
          (Except CWE.BackupFileRuntime.Failure
            (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat))
          (List CWE.BackupFileRuntime.Diagnostic))
        (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileExamples.laterAuthority
          (CWE.BackupFileRuntime.ObservationKey.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
          (@List.nil CWE.BackupFileRuntime.Diagnostic))
        (@Prod.mk
          (Except CWE.BackupFileRuntime.Failure
            (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat))
          (List CWE.BackupFileRuntime.Diagnostic)
          (@Except.ok CWE.BackupFileRuntime.Failure
            (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat)
            original)
          (@List.nil CWE.BackupFileRuntime.Diagnostic)))
      (And
        (@Eq
          (Prod
            (Except CWE.BackupFileRuntime.Failure
              (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
                CWE.BackupFileRuntime.Resource Nat))
            (List CWE.BackupFileRuntime.Diagnostic))
          (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileExamples.laterAuthority
            (CWE.BackupFileRuntime.ObservationKey.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
            (@List.nil CWE.BackupFileRuntime.Diagnostic))
          (@Prod.mk
            (Except CWE.BackupFileRuntime.Failure
              (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
                CWE.BackupFileRuntime.Resource Nat))
            (List CWE.BackupFileRuntime.Diagnostic)
            (@Except.ok CWE.BackupFileRuntime.Failure
              (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
                CWE.BackupFileRuntime.Resource Nat)
              later)
            (@List.nil CWE.BackupFileRuntime.Diagnostic)))
        (And
          (@Eq (Option Bool)
            (@CWE.BackupPlacement.authorization Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat original (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 9 (instOfNatNat 9)) CWE.BackupFileExamples.publicDirectory)
            (@some Bool false))
          (@Eq (Option Bool)
            (@CWE.BackupPlacement.authorization Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat later (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 9 (instOfNatNat 9)) CWE.BackupFileExamples.publicDirectory)
            (@some Bool true))))
) :=
CWE.BackupFileExamples.later_authorization_does_not_rewrite_original_observation

theorem backup_file_literal_witness : (
@CWE.ExposureOfBackupFile Unit Unit Unit Unit Unit
  CWE.BackupFileModelExamples.placement Unit.unit
) :=
CWE.BackupFileModelExamples.literal_witness

theorem backup_file_literal_does_not_require_content_read : (
And
  (@CWE.ExposureOfBackupFile Unit Unit Unit Unit Unit
    (@CWE.BackupContentAccess.placement Unit Unit Unit Unit Unit CWE.BackupFileModelExamples.unread) Unit.unit)
  (Not (@CWE.ExposureOfBackupFileWithContentRead Unit Unit Unit Unit Unit CWE.BackupFileModelExamples.unread Unit.unit))
) :=
CWE.BackupFileModelExamples.literal_does_not_require_content_read

theorem backup_file_body_equality_is_not_a_generic_premise : (
And
  (@CWE.ExposureOfBackupFile Unit (List Nat) (List Nat) Unit Unit CWE.BackupFileModelExamples.encoded Unit.unit)
  (And
    (@Ne (List Nat)
      (@List.cons Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))
        (@List.cons Nat (@OfNat.ofNat Nat 9 (instOfNatNat 9)) (@List.nil Nat)))
      (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@List.cons Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)) (@List.nil Nat))))
    (@Eq (List Nat)
      (@List.map Nat Nat Nat.pred
        (@List.cons Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))
          (@List.cons Nat (@OfNat.ofNat Nat 9 (instOfNatNat 9)) (@List.nil Nat))))
      (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7))
        (@List.cons Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)) (@List.nil Nat)))))
) :=
CWE.BackupFileModelExamples.body_equality_is_not_a_generic_premise

theorem backup_file_trace_facts_exist_at_different_observations : (
And
  (@CWE.BackupPlacement.backupOf Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.splitObservations false Unit.unit
    Unit.unit)
  (And
    (@CWE.BackupPlacement.storedIn Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.splitObservations false
      Unit.unit Unit.unit)
    (And
      (@CWE.BackupPlacement.accessible Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.splitObservations true
        Unit.unit Unit.unit)
      (@Eq (Option Bool)
        (@CWE.BackupPlacement.authorization Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.splitObservations true
          Unit.unit Unit.unit)
        (@some Bool false))))
) :=
CWE.BackupFileModelExamples.trace_facts_exist_at_different_observations

theorem backup_file_different_observations_cannot_be_joined : (
∀ (observation : Bool),
  Not (@CWE.ExposureOfBackupFile Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.splitObservations observation)
) :=
CWE.BackupFileModelExamples.different_observations_cannot_be_joined

theorem backup_file_earlier_denial_and_later_access_are_distinct : (
And
  (@Eq (Option Bool)
    (@CWE.BackupPlacement.authorization Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.changedAuthority false
      Unit.unit Unit.unit)
    (@some Bool false))
  (And
    (@CWE.BackupPlacement.accessible Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.changedAuthority true
      Unit.unit Unit.unit)
    (@Eq (Option Bool)
      (@CWE.BackupPlacement.authorization Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.changedAuthority true
        Unit.unit Unit.unit)
      (@some Bool true)))
) :=
CWE.BackupFileModelExamples.earlier_denial_and_later_access_are_distinct

theorem backup_file_earlier_authority_cannot_be_reused_at_later_access : (
∀ (observation : Bool),
  Not (@CWE.ExposureOfBackupFile Bool Unit Unit Unit Unit CWE.BackupFileModelExamples.changedAuthority observation)
) :=
CWE.BackupFileModelExamples.earlier_authority_cannot_be_reused_at_later_access

theorem backup_file_unrelated_public_container_cannot_supply_access : (
Not
  (@CWE.ExposureOfBackupFile Unit Unit Unit Bool Unit CWE.BackupFileModelExamples.splitContainers Unit.unit)
) :=
CWE.BackupFileModelExamples.unrelated_public_container_cannot_supply_access

theorem backup_file_archive_tag_alone_is_not_container_evidence : (
Not
  (@CWE.ExposureOfBackupFile Unit Unit Unit Unit Unit CWE.BackupFileModelExamples.noKind Unit.unit)
) :=
CWE.BackupFileModelExamples.archive_tag_alone_is_not_container_evidence

theorem backup_file_unknown_is_not_a_confirmed_denial : (
Not
  (@CWE.ExposureOfBackupFile Unit Unit Unit Unit Unit CWE.BackupFileModelExamples.unknownAuthority Unit.unit)
) :=
CWE.BackupFileModelExamples.unknown_is_not_a_confirmed_denial

theorem backup_file_literal_without_552_authority_alignment : (
And
  (@CWE.ExposureOfBackupFile Unit Unit Unit Unit Unit CWE.BackupFileModelExamples.placement Unit.unit)
  (Not
    (@CWE.FilesOrDirectoriesAccessibleToUnauthorizedActors Unit Unit Unit
      CWE.BackupFileModelExamples.differentlyAuthorized Unit.unit))
) :=
CWE.BackupFileModelExamples.literal_without_552_authority_alignment

theorem backup_file_explicit_552_alignment_supplies_container_witness : (
@CWE.FilesOrDirectoriesAccessibleToUnauthorizedActors
  Unit Unit Unit CWE.BackupFileModelExamples.aligned Unit.unit
) :=
CWE.BackupFileModelExamples.explicit_552_alignment_supplies_container_witness

theorem backup_file_actual_raw_backup_read_returns_original_body : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.readable.result.state.store
    CWE.BackupFileExamples.publicAfter)
  (And (@Eq Nat CWE.BackupFileSourceExamples.readable.result.state.version (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (And
      (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.readable.result.state.failure
        (@none CWE.BackupFileRuntime.Failure))
      (And
        (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileSourceExamples.readable.result.state.pending
          (@List.nil CWE.BackupFileRuntime.Input))
        (@Eq (List Nat)
          (CWE.BackupFileSourceExamples.contentSuccesses CWE.BackupFileSourceExamples.readable.result.state.trace)
          (@List.cons Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil Nat))))))
) :=
CWE.BackupFileSourceExamples.actual_raw_backup_read_returns_original_body

theorem backup_file_actual_raw_contents_refine_same_boundary_literal : (
@Exists
  (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    CWE.BackupFileRuntime.Resource Nat)
  fun model =>
  And
    (@Eq
      (Prod
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic))
      (CWE.BackupFileRuntime.observeContents CWE.BackupFileSourceExamples.readable CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic))
      (@Prod.mk
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic)
        (@Except.ok CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat)
          model)
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (@CWE.ExposureOfBackupFileWithContentRead Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
      CWE.BackupFileRuntime.Resource Nat model (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.BackupFileSourceExamples.actual_raw_contents_refine_same_boundary_literal

theorem backup_file_authorized_access_preserves_real_copy_and_listing : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.authorized.result.state.store
    CWE.BackupFileExamples.publicAfter)
  (And
    (@Eq Nat
      (@List.length CWE.BackupFileRuntime.CopyReceipt CWE.BackupFileSourceExamples.authorized.result.state.copies)
      (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
    (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.authorized.result.state.failure
      (@none CWE.BackupFileRuntime.Failure)))
) :=
CWE.BackupFileSourceExamples.authorized_access_preserves_real_copy_and_listing

theorem backup_file_accessible_authorized_container_is_not_literal_530 : (
@Exists
  (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    Nat)
  fun model =>
  And
    (@Eq
      (Prod
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic))
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.authorized CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic))
      (@Prod.mk
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic)
        (@Except.ok CWE.BackupFileRuntime.Failure
          (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat)
          model)
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (Not
      (@CWE.ExposureOfBackupFile Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
        CWE.BackupFileRuntime.Resource Nat model (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.BackupFileSourceExamples.accessible_authorized_container_is_not_literal_530

theorem backup_file_later_frame_read_is_real_but_not_in_original_frame : (
And
  (@Eq (List Nat)
    (CWE.BackupFileSourceExamples.contentSuccesses CWE.BackupFileSourceExamples.splitRead.result.state.trace)
    (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat)))
  (@Eq (List Nat) (CWE.BackupFileSourceExamples.contentSuccesses CWE.BackupFileSourceExamples.firstFrame.events)
    (@List.nil Nat))
) :=
CWE.BackupFileSourceExamples.later_frame_read_is_real_but_not_in_original_frame

theorem backup_file_content_read_from_later_frame_cannot_refine_original_observation : (
@Exists
  (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
    CWE.BackupFileRuntime.Resource Nat)
  fun model =>
  And
    (@Eq
      (Prod
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic))
      (CWE.BackupFileRuntime.observeContents CWE.BackupFileSourceExamples.splitRead CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic))
      (@Prod.mk
        (Except CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat))
        (List CWE.BackupFileRuntime.Diagnostic)
        (@Except.ok CWE.BackupFileRuntime.Failure
          (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
            CWE.BackupFileRuntime.Resource Nat)
          model)
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (Not
      (@CWE.ExposureOfBackupFileWithContentRead Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
        CWE.BackupFileRuntime.Resource Nat model (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.BackupFileSourceExamples.content_read_from_later_frame_cannot_refine_original_observation

theorem backup_file_unknown_or_duplicate_host_metadata_are_exact_errors : (
And
  (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownJob.result.state.failure
    (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.unknownJob))
  (And
    (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownJob.result.state.store
      CWE.BackupFileExamples.before)
    (And
      (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.duplicateJob.result.state.failure
        (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.ambiguousJob))
      (And
        (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateJob.result.state.store
          CWE.BackupFileExamples.before)
        (And
          (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownActor.result.state.failure
            (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.unknownActor))
          (And
            (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownActor.result.state.store
              CWE.BackupFileExamples.publicAfter)
            (And
              (@Eq (Option CWE.BackupFileRuntime.Failure)
                CWE.BackupFileSourceExamples.duplicateIntent.result.state.failure
                (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.ambiguousContainerIntent))
              (And
                (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateIntent.result.state.store
                  CWE.BackupFileExamples.publicAfter)
                (@Eq (List CWE.BackupFileRuntime.Input)
                  CWE.BackupFileSourceExamples.duplicateIntent.result.state.pending
                  (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.reading
                    (@List.nil CWE.BackupFileRuntime.Input))))))))))
) :=
CWE.BackupFileSourceExamples.unknown_or_duplicate_host_metadata_are_exact_errors

theorem backup_file_unknown_or_equal_duplicate_capabilities_never_default_to_access : (
And
  (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownCapability.result.state.failure
    (@some CWE.BackupFileRuntime.Failure
      (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPermission)))
  (And
    (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.duplicateCapability.result.state.failure
      (@some CWE.BackupFileRuntime.Failure
        (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.ambiguousPermission)))
    (And
      (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownCapability.result.state.store
        CWE.BackupFileExamples.publicAfter)
      (And
        (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateCapability.result.state.store
          CWE.BackupFileExamples.publicAfter)
        (@Eq (List CWE.BackupFileRuntime.Input) CWE.BackupFileSourceExamples.unknownCapability.result.state.pending
          (@List.cons CWE.BackupFileRuntime.Input CWE.BackupFileExamples.reading
            (@List.nil CWE.BackupFileRuntime.Input))))))
) :=
CWE.BackupFileSourceExamples.unknown_or_equal_duplicate_capabilities_never_default_to_access

theorem backup_file_unknown_or_ambiguous_raw_access_has_retained_inspection_diagnostics : (
And
  (@Eq (List CWE.BackupFileRuntime.Diagnostic)
    (@Prod.snd
      (Except CWE.BackupFileRuntime.Failure
        (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
          CWE.BackupFileRuntime.Resource Nat))
      (List CWE.BackupFileRuntime.Diagnostic)
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.unknownCapability CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (@List.cons CWE.BackupFileRuntime.Diagnostic
      (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.literal CWE.BackupFileExamples.key
        (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPermission))
      (@List.nil CWE.BackupFileRuntime.Diagnostic)))
  (@Eq (List CWE.BackupFileRuntime.Diagnostic)
    (@Prod.snd
      (Except CWE.BackupFileRuntime.Failure
        (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
          CWE.BackupFileRuntime.Resource Nat))
      (List CWE.BackupFileRuntime.Diagnostic)
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.duplicateCapability CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (@List.cons CWE.BackupFileRuntime.Diagnostic
      (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.literal CWE.BackupFileExamples.key
        (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.ambiguousPermission))
      (@List.nil CWE.BackupFileRuntime.Diagnostic)))
) :=
CWE.BackupFileSourceExamples.unknown_or_ambiguous_raw_access_has_retained_inspection_diagnostics

theorem backup_file_unknown_and_equal_duplicate_source_routes_fail_before_copy : (
And
  (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownRoute.result.state.failure
    (@some CWE.BackupFileRuntime.Failure
      (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownAlias)))
  (And
    (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.duplicateRoute.result.state.failure
      (@some CWE.BackupFileRuntime.Failure
        (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.ambiguousAlias)))
    (And
      (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownRoute.result.state.store
        CWE.BackupFileExamples.before)
      (And
        (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateRoute.result.state.store
          CWE.BackupFileExamples.before)
        (And
          (@Eq Nat CWE.BackupFileSourceExamples.unknownRoute.result.state.version (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
          (@Eq Nat CWE.BackupFileSourceExamples.duplicateRoute.result.state.version
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))))
) :=
CWE.BackupFileSourceExamples.unknown_and_equal_duplicate_source_routes_fail_before_copy

theorem backup_file_raw_handler_errors_remain_distinct_from_directory_access : (
And
  (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownHandler.result.state.failure
    (@some CWE.BackupFileRuntime.Failure
      (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownHandler)))
  (And
    (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.duplicateHandler.result.state.failure
      (@some CWE.BackupFileRuntime.Failure
        (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.ambiguousHandler)))
    (And
      (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownHandler.result.state.store
        CWE.BackupFileExamples.publicAfter)
      (And
        (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateHandler.result.state.store
          CWE.BackupFileExamples.publicAfter)
        (And
          (@Eq (List CWE.BackupFileRuntime.Diagnostic)
            (@Prod.snd
              (Except CWE.BackupFileRuntime.Failure
                (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
                  CWE.BackupFileRuntime.Resource Nat))
              (List CWE.BackupFileRuntime.Diagnostic)
              (CWE.BackupFileRuntime.observeContents CWE.BackupFileSourceExamples.unknownHandler
                CWE.BackupFileExamples.key (@List.nil CWE.BackupFileRuntime.Diagnostic)))
            (@List.cons CWE.BackupFileRuntime.Diagnostic
              (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.contents CWE.BackupFileExamples.key
                (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownHandler))
              (@List.nil CWE.BackupFileRuntime.Diagnostic)))
          (@Eq (List CWE.BackupFileRuntime.Diagnostic)
            (@Prod.snd
              (Except CWE.BackupFileRuntime.Failure
                (CWE.BackupContentAccess Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
                  CWE.BackupFileRuntime.Resource Nat))
              (List CWE.BackupFileRuntime.Diagnostic)
              (CWE.BackupFileRuntime.observeContents CWE.BackupFileSourceExamples.duplicateHandler
                CWE.BackupFileExamples.key (@List.nil CWE.BackupFileRuntime.Diagnostic)))
            (@List.cons CWE.BackupFileRuntime.Diagnostic
              (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.contents CWE.BackupFileExamples.key
                (CWE.BackupFileRuntime.Failure.file CWE.FileInformationRuntime.Failure.ambiguousHandler))
              (@List.nil CWE.BackupFileRuntime.Diagnostic)))))))
) :=
CWE.BackupFileSourceExamples.raw_handler_errors_remain_distinct_from_directory_access

theorem backup_file_create_permission_failures_preserve_actual_source_read : (
And
  (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.deniedWrite.result.state.failure
    (@some CWE.BackupFileRuntime.Failure
      (CWE.BackupFileRuntime.Failure.store
        (CWE.FileStoreOperations.Failure.file CWE.FileInformationRuntime.Failure.denied))))
  (And
    (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.unknownWrite.result.state.failure
      (@some CWE.BackupFileRuntime.Failure
        (CWE.BackupFileRuntime.Failure.store
          (CWE.FileStoreOperations.Failure.file CWE.FileInformationRuntime.Failure.unknownPermission))))
    (And
      (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.duplicateWrite.result.state.failure
        (@some CWE.BackupFileRuntime.Failure
          (CWE.BackupFileRuntime.Failure.store
            (CWE.FileStoreOperations.Failure.file CWE.FileInformationRuntime.Failure.ambiguousPermission))))
      (And
        (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.deniedWrite.result.state.store
          CWE.BackupFileExamples.before)
        (And
          (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.unknownWrite.result.state.store
            CWE.BackupFileExamples.before)
          (And
            (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.duplicateWrite.result.state.store
              CWE.BackupFileExamples.before)
            (@Eq (List CWE.BackupFileRuntime.SummaryEvent)
              (CWE.BackupFileRuntime.summary CWE.BackupFileSourceExamples.deniedWrite.result.state).trace
              (@List.cons CWE.BackupFileRuntime.SummaryEvent CWE.BackupFileRuntime.SummaryEvent.attempt
                (@List.cons CWE.BackupFileRuntime.SummaryEvent
                  (CWE.BackupFileRuntime.SummaryEvent.stage CWE.BackupFileRuntime.InputKind.copy)
                  (@List.cons CWE.BackupFileRuntime.SummaryEvent
                    (CWE.BackupFileRuntime.SummaryEvent.sourceRead CWE.BackupFileRuntime.SummaryAccess.obtained)
                    (@List.cons CWE.BackupFileRuntime.SummaryEvent
                      (CWE.BackupFileRuntime.SummaryEvent.error
                        (CWE.BackupFileRuntime.Failure.store
                          (CWE.FileStoreOperations.Failure.file CWE.FileInformationRuntime.Failure.denied)))
                      (@List.nil CWE.BackupFileRuntime.SummaryEvent)))))))))))
) :=
CWE.BackupFileSourceExamples.create_permission_failures_preserve_actual_source_read

theorem backup_file_an_existing_name_or_equal_body_does_not_supply_backup_origin : (
And
  (@Eq CWE.BackupFileRuntime.Store CWE.BackupFileSourceExamples.ordinaryNamed.result.state.store
    CWE.BackupFileExamples.publicAfter)
  (And
    (@Eq (List CWE.BackupFileRuntime.CopyReceipt) CWE.BackupFileSourceExamples.ordinaryNamed.result.state.copies
      (@List.nil CWE.BackupFileRuntime.CopyReceipt))
    (And
      (@Eq (Option CWE.BackupFileRuntime.Failure) CWE.BackupFileSourceExamples.ordinaryNamed.result.state.failure
        (@some CWE.BackupFileRuntime.Failure CWE.BackupFileRuntime.Failure.unknownReference))
      (@Eq (List CWE.BackupFileRuntime.Diagnostic)
        (@Prod.snd
          (Except CWE.BackupFileRuntime.Failure
            (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat))
          (List CWE.BackupFileRuntime.Diagnostic)
          (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.ordinaryNamed
            (CWE.BackupFileRuntime.ObservationKey.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
            (@List.nil CWE.BackupFileRuntime.Diagnostic)))
        (@List.cons CWE.BackupFileRuntime.Diagnostic
          (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.literal
            (CWE.BackupFileRuntime.ObservationKey.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
            CWE.BackupFileRuntime.Failure.notDirectoryObservation)
          (@List.nil CWE.BackupFileRuntime.Diagnostic)))))
) :=
CWE.BackupFileSourceExamples.an_existing_name_or_equal_body_does_not_supply_backup_origin

theorem backup_file_a_later_store_version_cannot_supply_the_selected_boundary : (
And
  (@Eq Nat CWE.BackupFileSourceExamples.changedAfterList.result.state.version (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
  (@Eq (List CWE.BackupFileRuntime.Diagnostic)
    (@Prod.snd
      (Except CWE.BackupFileRuntime.Failure
        (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
          CWE.BackupFileRuntime.Resource Nat))
      (List CWE.BackupFileRuntime.Diagnostic)
      (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.changedAfterList CWE.BackupFileExamples.key
        (@List.nil CWE.BackupFileRuntime.Diagnostic)))
    (@List.cons CWE.BackupFileRuntime.Diagnostic
      (CWE.BackupFileRuntime.Diagnostic.mk CWE.BackupFileRuntime.Inspection.literal CWE.BackupFileExamples.key
        CWE.BackupFileRuntime.Failure.staleReference)
      (@List.nil CWE.BackupFileRuntime.Diagnostic)))
) :=
CWE.BackupFileSourceExamples.a_later_store_version_cannot_supply_the_selected_boundary

theorem backup_file_a_later_copy_does_not_rewrite_the_original_frame : (
And
  (@Eq Nat CWE.BackupFileSourceExamples.historical.result.state.version (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
  (@Eq Bool
    (@Option.isSome
      (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
        CWE.BackupFileRuntime.Resource Nat)
      (@Except.toOption CWE.BackupFileRuntime.Failure
        (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
          CWE.BackupFileRuntime.Resource Nat)
        (@Prod.fst
          (Except CWE.BackupFileRuntime.Failure
            (CWE.BackupPlacement Nat CWE.BackupFileRuntime.Resource CWE.BackupFileRuntime.Resource
              CWE.BackupFileRuntime.Resource Nat))
          (List CWE.BackupFileRuntime.Diagnostic)
          (CWE.BackupFileRuntime.observeLiteral CWE.BackupFileSourceExamples.historical CWE.BackupFileExamples.key
            (@List.nil CWE.BackupFileRuntime.Diagnostic)))))
    true)
) :=
CWE.BackupFileSourceExamples.a_later_copy_does_not_rewrite_the_original_frame

end VulnologyTests.Proofs.BackupFileSourceExamples
