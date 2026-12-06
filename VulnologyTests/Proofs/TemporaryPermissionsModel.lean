import Vulnology.Mod.TemporaryPermissionsModel

namespace VulnologyTests.Proofs.TemporaryPermissionsModel

theorem case_378_configured_grant_needs_acquisition : (
open CWE.TemporaryPermissions in ∀ {E A R Op : Type} {m : TemporaryFilePermissions E A R Op} {e}, InsecureTemporaryFilePermissions m e → m.acquired e (m.assignment.target e)
) :=
CWE.TemporaryPermissions.temporary_file_weakness_requires_actual_acquisition

theorem case_379_exposure_needs_created_child : (
open CWE.TemporaryPermissions in ∀ {E A R D Op : Type} {m : TemporaryDirectoryPermissions E A R D Op} {e}, InsecureTemporaryDirectoryPermissions m e → m.temporaryFile e (m.file e) ∧ m.createdIn e (m.file e) (m.control.target e)
) :=
CWE.TemporaryPermissions.directory_weakness_retains_the_actual_created_file_and_parent

end VulnologyTests.Proofs.TemporaryPermissionsModel
