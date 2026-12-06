import VulnologyExamples.PrivilegeDropExamples

namespace VulnologyTests.Proofs.PrivilegeDropExamples

theorem drop_postcondition : (
open CWE CWE.PrivilegeDropExamples in ∀ {check attempt}, (drops check).Succeeded attempt ↔ attempt.post.administrator = false ∧ attempt.post.network = false
) :=
CWE.PrivilegeDropExamples.success_iff

theorem drop_correct_check : (
open CWE CWE.PrivilegeDropExamples in ∀ attempt, Decision.Correct ((drops repaired).Succeeded attempt) ((drops repaired).check attempt)
) :=
CWE.PrivilegeDropExamples.repaired_correct

theorem drop_repaired : (
open CWE CWE.PrivilegeDropExamples in ∀ attempt, ¬ ImproperPrivilegeDropCheck (drops repaired) attempt
) :=
CWE.PrivilegeDropExamples.repaired_excludes_drop_defect

theorem drop_unchecked_success : (
open CWE CWE.PrivilegeDropExamples in ImproperPrivilegeDropCheck (drops unchecked) ⟨true, ⟨false, false⟩⟩
) :=
CWE.PrivilegeDropExamples.unchecked_success_still_defective

theorem drop_unchecked_failure : (
open CWE CWE.PrivilegeDropExamples in ImproperPrivilegeDropCheck (drops unchecked) ⟨true, ⟨true, true⟩⟩
) :=
CWE.PrivilegeDropExamples.unchecked_failed_drop

theorem drop_retained_supplementary : (
open CWE CWE.PrivilegeDropExamples in ImproperPrivilegeDropCheck (drops administratorOnly) ⟨true, ⟨false, true⟩⟩
) :=
CWE.PrivilegeDropExamples.supplementary_privilege_retained

theorem drop_retained_not_success : (
open CWE CWE.PrivilegeDropExamples in ¬ (drops administratorOnly).Succeeded ⟨true, ⟨false, true⟩⟩
) :=
CWE.PrivilegeDropExamples.supplementary_privilege_not_success

theorem drop_false_failure : (
open CWE CWE.PrivilegeDropExamples in ImproperPrivilegeDropCheck (drops (fun _ => some false)) ⟨true, ⟨false, false⟩⟩
) :=
CWE.PrivilegeDropExamples.false_failure_is_also_wrong

theorem drop_failure_detected : (
open CWE CWE.PrivilegeDropExamples in ¬ ImproperPrivilegeDropCheck (drops repaired) ⟨true, ⟨true, true⟩⟩
) :=
CWE.PrivilegeDropExamples.correct_failure_detection

theorem drop_no_attempt : (
open CWE CWE.PrivilegeDropExamples in ∀ state, ¬ ImproperPrivilegeDropCheck (drops unchecked) ⟨false, state⟩
) :=
CWE.PrivilegeDropExamples.no_attempt_no_check_defect

theorem drop_outside_scope : (
open CWE CWE.PrivilegeDropExamples in ∀ attempt, ¬ ImproperPrivilegeDropCheck { drops unchecked with inScope := fun _ => False } attempt
) :=
CWE.PrivilegeDropExamples.outside_scope_no_check_defect

end VulnologyTests.Proofs.PrivilegeDropExamples
