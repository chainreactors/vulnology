import VulnologyExamples.InformationExposureExamples
import Vulnology.CWE.FileInformation

namespace VulnologyTests.Proofs.InformationExposureExamples__FileInformation

theorem case_532_private_log_file_still_records_sensitive_content : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in
  let req := { sample (.log 3) with access := some [((7, 9), false)] }
  ∃ p e, ∃ actual : evaluate raw req = .done p e,
    let log := insertionModel raw req p e actual
    let files : FileInformation Unit Artifact Nat Nat :=
      ⟨log.content, log.writtenLog, fun _ _ _ => False, fun _ _ => some false,
       fun _ _ => some false, fun _ _ _ _ => False⟩
    SensitiveInformationInLog log () ∧ ¬ SensitiveInformationInAccessibleFile files ()
) :=
open CWE CWE.InformationExposureExamples in by
  obtain ⟨p, e, actual, written⟩ := unreadable_log_is_532_without_200.1
  exact ⟨p, e, actual, written, fun ⟨_, _, _, _, _, impossible, _⟩ => impossible⟩

end VulnologyTests.Proofs.InformationExposureExamples__FileInformation
