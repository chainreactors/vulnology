import VulnologyExamples.PrivilegeDefinitionExamples
import Vulnology.Mod.PrivilegeAssignment
import Vulnology.CWE.PrivilegeDefinitionModel
import Vulnology.CWE.PrivilegePolicy

/-! Assignment and privilege-meaning defects are independent. This optional
composition loads both domains without coupling either base model to the other. -/
namespace CWE.PrivilegePolicyComposition

theorem correct_assignment_unsafe_definition :
    ¬ IncorrectPrivilegeAssignment
      (PrivilegeAssignmentExamples.assignment PrivilegeAssignmentExamples.repaired ⟨[0], []⟩) () ∧
      UnsafePrivilegeDefinition (PrivilegeDefinitionExamples.definition PrivilegePolicy.unsafeSingle) 0 :=
  ⟨PrivilegeAssignmentExamples.repaired_excludes_assignment _, PrivilegeDefinitionExamples.unsafe_single_right⟩

theorem wrong_assignment_sound_definition :
    IncorrectPrivilegeAssignment
      (PrivilegeAssignmentExamples.assignment PrivilegeAssignmentExamples.excess ⟨[], []⟩) () ∧
      ¬ UnsafePrivilegeDefinition (PrivilegeDefinitionExamples.definition PrivilegePolicy.repaired) 0 :=
  ⟨PrivilegeAssignmentExamples.excess_assignment, PrivilegeDefinitionExamples.repaired_excludes_unsafe 0⟩

theorem correct_assignment_unsafe_combination :
    ¬ IncorrectPrivilegeAssignment
      (PrivilegeAssignmentExamples.assignment PrivilegeAssignmentExamples.repaired ⟨[0, 1], []⟩) () ∧
      PrivilegeChaining (PrivilegeDefinitionExamples.definition PrivilegePolicy.unsafePair) 0 :=
  ⟨PrivilegeAssignmentExamples.repaired_excludes_assignment _, PrivilegeDefinitionExamples.unsafe_combination⟩

end CWE.PrivilegePolicyComposition
