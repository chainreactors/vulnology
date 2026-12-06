import Vulnology.Mod.PathEquivalence

namespace VulnologyTests.Proofs.PathEquivalence

theorem path_equivalence_single_dot : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure vulnerable "protected/./secret"
) :=
CWE.PathEquivalenceExamples.single_dot_alias

theorem path_equivalence_repeated_slash : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure vulnerable "protected//secret"
) :=
CWE.PathEquivalenceExamples.repeated_slash_alias

theorem path_equivalence_parent_cancellation : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure vulnerable "fake/../protected/secret"
) :=
CWE.PathEquivalenceExamples.parent_cancellation_alias

theorem path_equivalence_canonical_denied : (
open CWE CWE.PathEquivalenceExamples in spellingGate protectedName = false
) :=
CWE.PathEquivalenceExamples.canonical_spelling_is_denied

theorem path_equivalence_same_object : (
open CWE CWE.PathEquivalenceExamples in resolve protectedName = resolve "protected/./secret" ∧ resolve protectedName = resolve "protected//secret" ∧ resolve protectedName = resolve "fake/../protected/secret"
) :=
CWE.PathEquivalenceExamples.equal_identity_does_not_depend_on_spelling

theorem path_equivalence_nonreading_not_disclosure : (
open CWE CWE.PathEquivalenceExamples in ¬ PathEquivalenceDisclosure nonreading "protected/./secret"
) :=
CWE.PathEquivalenceExamples.equality_alone_is_not_disclosure

theorem path_equivalence_nonreading_incorrect_use : (
open CWE CWE.PathEquivalenceExamples in IncorrectlyResolvedReference nonreading.reference "protected/./secret"
) :=
CWE.PathEquivalenceExamples.nonreading_use_can_still_be_incorrect

theorem path_equivalence_inside_directory : (
open CWE CWE.PathEquivalenceExamples in ¬ PathTraversal CWE.PathExamples.paths "protected/./secret"
) :=
CWE.PathEquivalenceExamples.alias_stays_inside_directory

theorem path_equivalence_public_alias_safe : (
open CWE CWE.PathEquivalenceExamples in ¬ PathEquivalenceDisclosure vulnerable "public/./file"
) :=
CWE.PathEquivalenceExamples.harmless_public_alias

theorem path_equivalence_different_object : (
open CWE CWE.PathEquivalenceExamples in ¬ aliases protectedName "public/file" protectedObject
) :=
CWE.PathEquivalenceExamples.different_objects_cannot_be_aliases

theorem path_equivalence_same_name : (
open CWE CWE.PathEquivalenceExamples in ¬ aliases protectedName protectedName protectedObject
) :=
CWE.PathEquivalenceExamples.original_name_is_not_alternative

theorem path_equivalence_guarded_all : (
open CWE CWE.PathEquivalenceExamples in ∀ request, ¬ PathEquivalenceDisclosure guarded request
) :=
CWE.PathEquivalenceExamples.guarded_all_requests_safe

theorem path_equivalence_guard_rejects : (
open CWE CWE.PathEquivalenceExamples in select "protected/./secret" = none
) :=
CWE.PathEquivalenceExamples.guard_rejects_alias

theorem path_equivalence_lifts_to_reference : (
open CWE CWE.PathEquivalenceExamples in IncorrectlyResolvedReference vulnerable.reference "protected/./secret"
) :=
CWE.pathEquivalenceDisclosure_implies_incorrectResolution CWE.PathEquivalenceExamples.single_dot_alias

theorem path_equivalence_guarded_output : (
open CWE CWE.PathEquivalenceExamples in ∀ name returned, select name = some returned → intended returned
) :=
by intro name returned delivered; exact CWE.PathEquivalenceExamples.select_returns_intended delivered

theorem case_41_to_706_refinement : (
open CWE in ∀ {Request Resource : Type} {m : PathEquivalence Request Resource} {request : Request}
    (h : PathEquivalenceDisclosure m request),
  IncorrectlyResolvedReference m.reference request
) :=
@CWE.pathEquivalenceDisclosure_implies_incorrectResolution

end VulnologyTests.Proofs.PathEquivalence
