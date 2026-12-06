import Vulnology.CWE.DropExceptional

namespace VulnologyTests.Proofs.DropExceptional

theorem drop_exceptional_missing : (
open CWE CWE.PrivilegeDropExamples in ImproperExceptionalConditionCheck ((drops unchecked).exceptionalChecks (fun _ => True)) ⟨true, ⟨false, false⟩⟩
) :=
CWE.DropExceptionalExamples.unchecked_promotes_to_exceptional_check

theorem drop_exceptional_repaired : (
open CWE CWE.PrivilegeDropExamples in ∀ attempt, ¬ ImproperExceptionalConditionCheck ((drops repaired).exceptionalChecks (fun _ => True)) attempt
) :=
CWE.DropExceptionalExamples.repaired_excludes_exceptional_check

theorem drop_exceptional_success_complement : (
open CWE CWE.PrivilegeDropExamples in ((drops repaired).exceptionalChecks (fun _ => True)).check ⟨true, ⟨false, false⟩⟩ () = some false
) :=
CWE.DropExceptionalExamples.success_signal_complemented

theorem drop_exceptional_failure_complement : (
open CWE CWE.PrivilegeDropExamples in ((drops repaired).exceptionalChecks (fun _ => True)).check ⟨true, ⟨false, true⟩⟩ () = some true
) :=
CWE.DropExceptionalExamples.failure_signal_complemented

theorem drop_exceptional_absence_preserved : (
open CWE CWE.PrivilegeDropExamples in ((drops unchecked).exceptionalChecks (fun _ => True)).check ⟨true, ⟨false, false⟩⟩ () = none
) :=
by rfl

theorem case_273_to_754_refinement : (
open CWE in ∀ {Attempt : Type} {Capability : Type}
  {m : PrivilegeDropCheck Attempt Capability} {unusual : Attempt → Prop} {attempt : Attempt},
  unusual attempt →
    (ImproperPrivilegeDropCheck m attempt ↔
      ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) attempt)
) :=
@CWE.privilegeDropCheck_failure_iff_exceptionalCheck_failure

end VulnologyTests.Proofs.DropExceptional
