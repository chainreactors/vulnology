import VulnologyExamples.IdentifierAssignmentExamples

namespace VulnologyTests.Proofs.IdentifierAssignmentExamples

theorem case_694_mutually_exclusive_assignments : (
open CWE CWE.IdentifierAssignmentExamples in ¬ UseOfMultipleResourcesWithDuplicateIdentifier (alternatives false) ()
) :=
CWE.IdentifierAssignmentExamples.separate_states

theorem case_694_collision_in_a_possible_joint_state : (
open CWE CWE.IdentifierAssignmentExamples in UseOfMultipleResourcesWithDuplicateIdentifier (alternatives true) ()
) :=
CWE.IdentifierAssignmentExamples.possible_joint_state

end VulnologyTests.Proofs.IdentifierAssignmentExamples
