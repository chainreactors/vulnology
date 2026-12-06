import Vulnology.CWE.BackupFileModel

namespace VulnologyTests.Proofs.BackupFileModel

theorem case_530_to_552_refinement : (
open CWE in ∀ {Observation Backup Origin Container Actor : Type}
  {m : BackupPlacement Observation Backup Origin Container Actor}
  {files : FileAccess Observation Container Actor} {observation : Observation},
  ExposureOfBackupFile m observation →
    (∀ (container : Container) (kind : BackupContainerKind),
        m.containerKind observation container kind → files.fileOrDirectory container) →
      (∀ (container : Container) (actor : Actor),
          m.accessible observation container actor → files.accessible observation container actor) →
        (∀ (container : Container) (actor : Actor),
            m.authorization observation actor container = Option.some Bool.false →
              files.authorization actor container = Option.some Bool.false) →
          FilesOrDirectoriesAccessibleToUnauthorizedActors files observation
) :=
@CWE.backup_exposure_to_552_with_alignment

end VulnologyTests.Proofs.BackupFileModel
