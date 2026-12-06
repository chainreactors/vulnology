import Vulnology.CWE.IdentifierCollisionResolution
import VulnologyExamples.IdentifierAssignmentExamples

namespace VulnologyTests.Proofs.IdentifierCollisionResolution__IdentifierAssignmentExamples

theorem case_694_and_99_actual_lookup_has_two_reachable_targets : (
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in UseOfMultipleResourcesWithDuplicateIdentifier (alternatives true) () ∧
  ImproperControlOfResourceIdentifiers (names true true none none) ()
) :=
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in by
  refine ⟨possible_joint_state, ResourceIdentifiers.sharedIdentifier_implies_failedControl
    (input := ()) (key := ()) possible_joint_state (fun _ _ => rfl) trivial trivial trivial trivial
    (Or.inl ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩)
    ⟨false, rfl, rfl⟩ (fun _ _ _ _ _ => Or.inr rfl) ?_⟩
  exact fun _ _ first second => first.trans second.symm

theorem case_694_duplicate_assignment_filtered_out_by_the_actual_resolver : (
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in UseOfMultipleResourcesWithDuplicateIdentifier (alternatives true) () ∧
  ¬ ImproperControlOfResourceIdentifiers (names true false none none) ()
) :=
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in ⟨possible_joint_state, contained⟩

theorem case_694_name_never_used_as_an_identifier : (
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in UseOfMultipleResourcesWithDuplicateIdentifier (alternatives true) () ∧
  ¬ ImproperControlOfResourceIdentifiers (names false true none none) ()
) :=
open CWE CWE.ResourceNaming.Examples CWE.IdentifierAssignmentExamples in ⟨possible_joint_state, built_only.2⟩

end VulnologyTests.Proofs.IdentifierCollisionResolution__IdentifierAssignmentExamples
