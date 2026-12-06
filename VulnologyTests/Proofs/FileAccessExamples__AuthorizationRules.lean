import VulnologyExamples.FileAccessExamples
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.FileAccessExamples__AuthorizationRules

theorem case_552_can_expose_the_file_despite_a_correct_denial : (
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in
  let files := fileModel fileRun
  let checked : Authorization (Resource × Nat) :=
    ⟨⟨fun ra => files.fileOrDirectory ra.1, fun ra => files.authorization ra.2 ra.1 = some true,
       fun ra => files.authorization ra.2 ra.1 = some true, fun ra => files.accessible () ra.1 ra.2⟩,
      fun _ => True, fun ra => files.authorization ra.2 ra.1⟩
  let request := (fileResource 1, 7)
  FilesOrDirectoriesAccessibleToUnauthorizedActors files () ∧ checked.access.effective request ∧
    checked.check request = some false ∧ ¬ ImproperAuthorization checked request
) :=
open CWE CWE.FileAccessRuntime CWE.FileAccessExamples in by
  refine ⟨public_file_is_really_accessible_to_denied_actor, ⟨rfl, by decide⟩, by decide,
    correctAuthorization_excludes_improperAuthorization ?_⟩
  exact ⟨false, by decide, ⟨fun h => Bool.noConfusion h, fun h => by
    have denied : (fileModel fileRun).authorization 7 (fileResource 1) = some false := by decide
    exact Bool.noConfusion (Option.some.inj (denied.symm.trans h))⟩⟩

end VulnologyTests.Proofs.FileAccessExamples__AuthorizationRules
