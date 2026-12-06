import Vulnology.Mod.PrivilegeAssignment

namespace VulnologyTests.Proofs.PrivilegeAssignment

theorem privilege_assignment_repaired : (
open CWE CWE.PrivilegeAssignmentExamples in ∀ request, ¬ IncorrectPrivilegeAssignment (assignment repaired request) ()
) :=
CWE.PrivilegeAssignmentExamples.repaired_excludes_assignment

theorem privilege_assignment_excess : (
open CWE CWE.PrivilegeAssignmentExamples in IncorrectPrivilegeAssignment (assignment excess ⟨[], []⟩) ()
) :=
CWE.PrivilegeAssignmentExamples.excess_assignment

theorem privilege_assignment_lost : (
open CWE CWE.PrivilegeAssignmentExamples in IncorrectPrivilegeAssignment (assignment stripped ⟨[7], [7]⟩) ()
) :=
CWE.PrivilegeAssignmentExamples.lost_privilege_assignment

theorem privilege_assignment_no_event : (
open CWE CWE.PrivilegeAssignmentExamples in ∀ request, ¬ IncorrectPrivilegeAssignment { assignment excess request with occurred := fun _ => False } ()
) :=
CWE.PrivilegeAssignmentExamples.no_assignment_no_266

theorem privilege_assignment_not_modification : (
open CWE CWE.PrivilegeAssignmentExamples in ¬ IncorrectPrivilegeAssignment { assignment excess ⟨[], []⟩ with management := { (assignment excess ⟨[], []⟩).management with operation := .modify } } ()
) :=
CWE.PrivilegeAssignmentExamples.modification_not_assignment

theorem privilege_assignment_duplicate : (
open CWE CWE.PrivilegeAssignmentExamples in ¬ IncorrectPrivilegeAssignment (assignment (fun request => request.expected ++ request.expected) ⟨[0], []⟩) ()
) :=
CWE.PrivilegeAssignmentExamples.duplicate_not_extra_control

theorem privilege_assignment_irrelevant_difference : (
open CWE CWE.PrivilegeAssignmentExamples in ¬ IncorrectPrivilegeAssignment { assignment excess ⟨[], []⟩ with management := { (assignment excess ⟨[], []⟩).management with sphere := fun _ _ (_ : Nat) => False } } ()
) :=
CWE.PrivilegeAssignmentExamples.irrelevant_output_difference

theorem case_266_to_269_refinement : (
open CWE in ∀ {Actor : Type} {Privilege : Type}
  {Capability : Type} {m : PrivilegeAssignment Actor Privilege Capability} {actor : Actor},
  IncorrectPrivilegeAssignment m actor → ImproperPrivilegeManagement m.management actor
) :=
@CWE.incorrectPrivilegeAssignment_implies_improperManagement

end VulnologyTests.Proofs.PrivilegeAssignment
