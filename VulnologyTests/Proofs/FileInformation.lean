import Vulnology.CWE.FileInformation

namespace VulnologyTests.Proofs.FileInformation

theorem case_532_to_538_log_file_reader_with_denied_content : (
open CWE in ∀ {O C I A : Type} (log : InformationInsertion O C I) (file : FileInformation O C I A) o,
  log.content = file.content →
  (∀ entry, log.writtenLog o entry → file.placed o entry) →
  (∀ entry info, log.writtenLog o entry → log.content.SensitiveAt o entry info →
    ∃ actor, file.accessible o entry actor ∧ file.containerAuthorization actor entry = some true ∧
      file.informationAuthorization actor info = some false) →
  SensitiveInformationInLog log o → SensitiveInformationInAccessibleFile file o
) :=
by
  intro O C I A log file o same placed readers
  rintro ⟨entry, info, sensitive, written⟩
  obtain ⟨actor, accessible, allowed, denied⟩ := readers entry info written sensitive
  rw [same] at sensitive
  exact ⟨entry, info, actor, sensitive, placed entry written, accessible, allowed, denied⟩

end VulnologyTests.Proofs.FileInformation
