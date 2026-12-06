import Vulnology.CWE.BrowserStorageModel
import Vulnology.CWE.FileAccessModel

namespace VulnologyTests.Proofs.BrowserStorageModel__FileAccessModel

theorem case_539_to_552_persistent_cookie_file_access : (
open CWE in ∀ {O C I R A : Type} (jar : PersistentCookieInformation O C I) (files : FileAccess O R A)
    (storedIn : O → C → R → Prop) o,
  (∀ cookie, jar.usedCookie o cookie → jar.persistent o cookie → ∃ file, storedIn o cookie file ∧ files.fileOrDirectory file) →
  (∀ cookie file info, storedIn o cookie file → jar.content.SensitiveAt o cookie info →
    ∃ actor, files.accessible o file actor ∧ files.authorization actor file = some false) →
  SensitiveInformationInPersistentCookie jar o → FilesOrDirectoriesAccessibleToUnauthorizedActors files o
) :=
by
  intro O C I R A jar files storedIn o loc access
  rintro ⟨cookie, info, sensitive, used, persists⟩
  obtain ⟨file, placed, kind⟩ := loc cookie used persists
  obtain ⟨actor, readable, denied⟩ := access cookie file info placed sensitive
  exact ⟨file, actor, kind, readable, denied⟩

end VulnologyTests.Proofs.BrowserStorageModel__FileAccessModel
