import VulnologyExamples.EncapsulationParentsExamples

namespace VulnologyTests.Proofs.EncapsulationParentsExamples

theorem encapsulation_parents_approved_rule : (
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in ∀ (s : MemberSurface) (applies : Bool), ImproperAdherenceToCodingStandards (project s applies) ↔ applies = true ∧ InsufficientEncapsulation s.boundary
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in project_iff

theorem encapsulation_parents_outside_scope : (
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in ¬ ImproperAdherenceToCodingStandards (project ⟨2, .publicAccess, .privateAccess, .representation⟩ false)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in fun h => Bool.noConfusion ((project_iff _ false).mp h).1

theorem encapsulation_parents_observed_grant : (
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in ∀ d : DataDeclaration, CriticalDataElementDeclaredPublic d.model d.site → IncorrectCriticalResourcePermissions (permissions d) true
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in observed_grant

theorem encapsulation_parents_unobserved_grant : (
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in ∀ d : DataDeclaration, ¬ IncorrectCriticalResourcePermissions (permissions d) false
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in no_observed_grant

theorem encapsulation_parents_same_declaration_no_event : (
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in let d : DataDeclaration := ⟨8, .publicAccess, true, .privateAccess⟩; CriticalDataElementDeclaredPublic d.model d.site ∧ ¬ IncorrectCriticalResourcePermissions (permissions d) false
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ParentExamples in And.intro ((DataDeclaration.violated_iff _).mp rfl) (no_observed_grant _)

end VulnologyTests.Proofs.EncapsulationParentsExamples
