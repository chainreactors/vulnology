import Vulnology.CWE.AccessibleShell

namespace VulnologyTests.Proofs.AccessibleShell

theorem case_553_shell_exposed : (
open CWE CWE.AccessibleShell in (⟨true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_553_not_accessible : (
open CWE CWE.AccessibleShell in ¬ (⟨true,false,true,true⟩ : Sample).finding
) :=
by decide

theorem case_553_authorized_actor : (
open CWE CWE.AccessibleShell in ¬ (⟨true,true,false,true⟩ : Sample).finding
) :=
by decide

theorem case_553_not_a_file : (
open CWE CWE.AccessibleShell in ¬ (⟨false,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_553_fixed_script : (
open CWE CWE.AccessibleShell in FilesOrDirectoriesAccessibleToUnauthorizedActors fixedScript.model.files () ∧ ¬ fixedScript.finding
) :=
CWE.AccessibleShell.fixed_script

theorem case_553_to_552 : (
open CWE CWE.AccessibleShell in ∀ {Run Resource Actor Command : Type} {m : Model Run Resource Actor Command} {run : Run}, CommandShellInAccessibleDirectory m run → FilesOrDirectoriesAccessibleToUnauthorizedActors m.files run
) :=
CWE.AccessibleShell.to_552

end VulnologyTests.Proofs.AccessibleShell
