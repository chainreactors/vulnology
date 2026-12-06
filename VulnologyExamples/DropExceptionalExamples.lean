import VulnologyExamples.PrivilegeDropExamples
import Vulnology.Mod.ExceptionalCheck
import Vulnology.CWE.DropExceptionalCheck

namespace CWE.DropExceptionalExamples

open PrivilegeDropExamples

theorem unchecked_promotes_to_exceptional_check :
    ImproperExceptionalConditionCheck ((drops unchecked).exceptionalChecks (fun _ => True))
      ⟨true, ⟨false, false⟩⟩ :=
  (privilegeDropCheck_failure_iff_exceptionalCheck_failure trivial).mp unchecked_success_still_defective

theorem repaired_excludes_exceptional_check (attempt) :
    ¬ ImproperExceptionalConditionCheck ((drops repaired).exceptionalChecks (fun _ => True)) attempt := by
  intro failure
  exact repaired_excludes_drop_defect attempt
    ((privilegeDropCheck_failure_iff_exceptionalCheck_failure trivial).mpr failure)

theorem success_signal_complemented :
    ((drops repaired).exceptionalChecks (fun _ => True)).check ⟨true, ⟨false, false⟩⟩ () = some false :=
  rfl

theorem failure_signal_complemented :
    ((drops repaired).exceptionalChecks (fun _ => True)).check ⟨true, ⟨false, true⟩⟩ () = some true :=
  rfl

end CWE.DropExceptionalExamples
