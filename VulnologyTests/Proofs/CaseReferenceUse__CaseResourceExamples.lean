import Vulnology.CWE.CaseReferenceUse
import VulnologyExamples.CaseResourceExamples

namespace VulnologyTests.Proofs.CaseReferenceUse__CaseResourceExamples

theorem case_178_and_706_folded_name_opens_outside_the_selected_resource_set : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model foldedProgram (request sensitive) overmatched overmatched_actual) () ∧
  IncorrectlyResolvedReference (referenceResolution foldedProgram (fun _ id => id = 4)) (request sensitive)
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ⟨folded_case_sensitive_resource, caseMismatch_resolvesAndOpensOutside overmatched_actual folded_case_sensitive_resource rfl (by decide) rfl (by decide)⟩

theorem case_178_a_missed_resource_does_not_open_another_one : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive) missed missed_actual) () ∧
  ∀ intended, ¬ IncorrectlyResolvedReference (referenceResolution exactProgram intended) (request insensitive)
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ⟨missed_case_insensitive_resource, fun _ => noOpenedResource_excludes_wrongReference missed_actual (fun _ impossible => by cases impossible)⟩

theorem case_178_existence_query_does_not_open_the_reported_target : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive .determineExistence) property property_actual) () ∧
  ∀ intended, ¬ IncorrectlyResolvedReference (referenceResolution exactProgram intended) (request insensitive .determineExistence)
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ⟨incorrect_resource_property, fun _ => noOpenedResource_excludes_wrongReference property_actual (fun _ impossible => by cases impossible)⟩

theorem case_178_opened_wrong_case_name_is_inside_the_approved_sphere : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model foldedProgram (request sensitive) overmatched overmatched_actual) () ∧
  ¬ IncorrectlyResolvedReference (referenceResolution foldedProgram (fun _ id => id = sensitive.identity)) (request sensitive)
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in by
  refine ⟨folded_case_sensitive_resource, ?_⟩
  rintro ⟨_, _, id, _, ⟨actual, ran, _, _, identity⟩, _, outside⟩
  obtain rfl : actual = overmatched := Evaluation.ran.inj (ran.symm.trans overmatched_actual)
  exact outside identity.symm

end VulnologyTests.Proofs.CaseReferenceUse__CaseResourceExamples
