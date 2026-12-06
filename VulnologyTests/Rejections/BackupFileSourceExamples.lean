import VulnologyTests.Assert
import VulnologyExamples.BackupFileSourceExamples

namespace VulnologyTests.Rejections.BackupFileSourceExamples

-- backup-file-protected-read-as-success
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in exposed.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-private-directory-as-accessible
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in privateBackup.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-missing-intent-as-known
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in (observeLiteral missingIntent key []).1.toOption.isSome = true
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-archive-as-supported
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in archived.result.state.copies.length = 1
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-stale-reference-as-current
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in stale.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-authorized-access-as-denied
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in authorized.result.state.failure = some (.file .denied)
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-later-read-as-original-event
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in contentSuccesses firstFrame.events = [0]
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-unknown-job-as-success
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in unknownJob.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-equal-duplicate-job-as-success
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in duplicateJob.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-unknown-actor-as-known
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in unknownActor.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-equal-duplicate-intent-as-known
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in duplicateIntent.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-unknown-capability-without-diagnostic
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in (observeLiteral unknownCapability key []).2 = []
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-duplicate-capability-as-access
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in duplicateCapability.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-unknown-source-route-as-copy
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in unknownRoute.result.state.store = publicAfter
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-unknown-handler-as-content-read
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in unknownHandler.result.state.failure = none
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-denied-create-as-copied
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in deniedWrite.result.state.store = publicAfter
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-ordinary-name-as-backup-receipt
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in ordinaryNamed.result.state.copies.length = 1
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-selected-old-version-as-current
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in (observeLiteral changedAfterList key []).1.toOption.isSome = true
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in by rfl

-- backup-file-different-observations-as-one-witness
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in ExposureOfBackupFile BackupFileModelExamples.splitObservations true
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in BackupFileModelExamples.literal_witness

-- backup-file-archive-tag-as-kind-evidence
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in ExposureOfBackupFile BackupFileModelExamples.noKind ()
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in BackupFileModelExamples.literal_witness

-- backup-file-unknown-authority-as-denial
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in ExposureOfBackupFile BackupFileModelExamples.unknownAuthority ()
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in BackupFileModelExamples.literal_witness

-- backup-file-taxonomy-as-authority-alignment
expect_proof_error
example : (
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in FilesOrDirectoriesAccessibleToUnauthorizedActors BackupFileModelExamples.differentlyAuthorized ()
) :=
open CWE CWE.BackupFileRuntime CWE.BackupFileExamples CWE.BackupFileSourceExamples in BackupFileModelExamples.explicit_552_alignment_supplies_container_witness

end VulnologyTests.Rejections.BackupFileSourceExamples
