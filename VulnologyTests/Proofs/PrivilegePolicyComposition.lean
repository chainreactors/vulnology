import Vulnology.CWE.PrivilegePolicyComposition

namespace VulnologyTests.Proofs.PrivilegePolicyComposition

theorem privilege_correct_assignment_unsafe_definition : (
open CWE CWE.PrivilegeAssignmentExamples CWE.PrivilegeDefinitionExamples CWE.PrivilegePolicyComposition in ¬ IncorrectPrivilegeAssignment (assignment repaired ⟨[0], []⟩) () ∧ UnsafePrivilegeDefinition (definition PrivilegePolicy.unsafeSingle) 0
) :=
CWE.PrivilegePolicyComposition.correct_assignment_unsafe_definition

theorem privilege_wrong_assignment_sound_definition : (
open CWE CWE.PrivilegeAssignmentExamples CWE.PrivilegeDefinitionExamples CWE.PrivilegePolicyComposition in IncorrectPrivilegeAssignment (assignment excess ⟨[], []⟩) () ∧ ¬ UnsafePrivilegeDefinition (definition PrivilegePolicy.repaired) 0
) :=
CWE.PrivilegePolicyComposition.wrong_assignment_sound_definition

theorem privilege_correct_assignment_unsafe_combination : (
open CWE CWE.PrivilegeAssignmentExamples CWE.PrivilegeDefinitionExamples CWE.PrivilegePolicyComposition in ¬ IncorrectPrivilegeAssignment (assignment repaired ⟨[0, 1], []⟩) () ∧ PrivilegeChaining (definition PrivilegePolicy.unsafePair) 0
) :=
CWE.PrivilegePolicyComposition.correct_assignment_unsafe_combination

end VulnologyTests.Proofs.PrivilegePolicyComposition
