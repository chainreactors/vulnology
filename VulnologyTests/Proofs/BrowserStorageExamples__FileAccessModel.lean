import VulnologyExamples.BrowserStorageExamples
import Vulnology.CWE.FileAccessModel

namespace VulnologyTests.Proofs.BrowserStorageExamples__FileAccessModel

theorem case_539_owner_readable_cookie_file_excludes_552 : (
open CWE CWE.BrowserStorageRuntime CWE.BrowserStorageExamples in
  let jar := persistentCookieModel cookieRun
  let files : FileAccess Unit Cookie Bool :=
    ⟨jar.persistent (), fun o c owner => jar.usedCookie o c ∧ owner = true, fun owner _ => some owner⟩
  SensitiveInformationInPersistentCookie jar () ∧ ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors files ()
) :=
open CWE CWE.BrowserStorageExamples in by
  refine ⟨actual_sealed_persistent_cookie_is_539_without_read_or_unauthorized_actor, ?_⟩
  rintro ⟨_, owner, _, ⟨_, allowed⟩, denied⟩
  exact Bool.noConfusion (allowed.symm.trans (Option.some.inj denied))

end VulnologyTests.Proofs.BrowserStorageExamples__FileAccessModel
