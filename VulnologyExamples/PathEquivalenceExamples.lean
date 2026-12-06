import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathAliases
import Vulnology.CWE.CWE41PathEquivalence

namespace CWE.PathEquivalenceExamples

open PathExamples

def protectedName : String := "protected/secret"
def protectedObject : Location := ["secret", "protected", "sandbox"]

def resolve (name : String) : Location := PathExamples.resolve root name
def intended (target : Location) : Prop := target ≠ protectedObject

instance (target : Location) : Decidable (intended target) := inferInstanceAs (Decidable (_ ≠ _))

def spellingGate (name : String) : Bool := name != protectedName

def reference (gate : String → Bool) : ReferenceResolution String String Location where
  inScope := fun _ => True
  supplied := fun request name => name = request
  resolves := fun _ name target => target = resolve name
  intended := fun _ target => intended target
  uses := fun request name target => name = request ∧ gate name = true ∧ target = resolve name

def aliases (original alternative : String) (target : Location) : Prop :=
  original ≠ alternative ∧ target = resolve original ∧ target = resolve alternative ∧
    ("." ∈ components alternative ∨ "" ∈ components alternative ∨ ".." ∈ components alternative)

def model (gate : String → Bool) (readContents : Bool) : PathEquivalence String Location where
  reference := reference gate
  aliases := fun _ => aliases
  aliasBinding := fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  discloses := fun request name target => readContents = true ∧ (reference gate).uses request name target
  disclosureBinding := fun _ _ _ h => h.2

abbrev vulnerable := model spellingGate true
abbrev nonreading := model spellingGate false
abbrev guarded := model (fun name => decide (intended (resolve name))) true

theorem single_dot_alias : PathEquivalenceDisclosure vulnerable "protected/./secret" := by
  refine ⟨trivial, protectedName, "protected/./secret", protectedObject, ?_, rfl, ?_, ?_⟩
  · exact ⟨by decide, rfl, rfl, Or.inl (by decide)⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun h => h rfl

theorem repeated_slash_alias : PathEquivalenceDisclosure vulnerable "protected//secret" := by
  refine ⟨trivial, protectedName, "protected//secret", protectedObject, ?_, rfl, ?_, ?_⟩
  · exact ⟨by decide, rfl, rfl, Or.inr (Or.inl (by decide))⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun h => h rfl

theorem parent_cancellation_alias : PathEquivalenceDisclosure vulnerable "fake/../protected/secret" := by
  refine ⟨trivial, protectedName, "fake/../protected/secret", protectedObject, ?_, rfl, ?_, ?_⟩
  · exact ⟨by decide, rfl, rfl, Or.inr (Or.inr (by decide))⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact fun h => h rfl

theorem canonical_spelling_is_denied : spellingGate protectedName = false := rfl

theorem equal_identity_does_not_depend_on_spelling :
    resolve protectedName = resolve "protected/./secret" ∧
    resolve protectedName = resolve "protected//secret" ∧
    resolve protectedName = resolve "fake/../protected/secret" := ⟨rfl, rfl, rfl⟩

theorem equality_alone_is_not_disclosure : ¬ PathEquivalenceDisclosure nonreading "protected/./secret" := by
  apply noDisclosure_excludes_pathEquivalence
  intro _ _ disclosed
  exact Bool.noConfusion disclosed.1

theorem nonreading_use_can_still_be_incorrect : IncorrectlyResolvedReference nonreading.reference "protected/./secret" := by
  exact ⟨trivial, "protected/./secret", protectedObject, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun h => h rfl⟩

theorem alias_stays_inside_directory : ¬ PathTraversal PathExamples.paths "protected/./secret" := by
  rintro ⟨_, name, target, supplied, _, _, resolved, outside⟩
  cases supplied
  have same : target = protectedObject := resolved
  apply outside
  rw [same]
  change beneath root protectedObject
  decide

theorem harmless_public_alias : ¬ PathEquivalenceDisclosure vulnerable "public/./file" := by
  rintro ⟨_, original, alternative, target, alias, supplied, _, outside⟩
  cases supplied
  have same : target = ["file", "public", "sandbox"] := alias.2.2.1
  apply outside
  change target ≠ protectedObject
  rw [same]
  decide

theorem different_objects_cannot_be_aliases : ¬ aliases protectedName "public/file" protectedObject := by
  intro alias
  exact (by decide : protectedObject ≠ resolve "public/file") alias.2.2.1

theorem original_name_is_not_alternative : ¬ aliases protectedName protectedName protectedObject := fun h => h.1 rfl

theorem guarded_all_disclosures_intended request name target
    (disclosed : guarded.discloses request name target) : guarded.reference.intended request target := by
  have checked := of_decide_eq_true disclosed.2.2.1
  exact disclosed.2.2.2.symm ▸ checked

theorem guarded_all_requests_safe (request) : ¬ PathEquivalenceDisclosure guarded request :=
  intendedDisclosures_exclude_pathEquivalence guarded_all_disclosures_intended request

def select (name : String) : Option Location :=
  DataTransform.transformThenValidate resolve intended name

theorem select_returns_intended {name returned} (delivered : select name = some returned) : intended returned :=
  DataTransform.transformThenValidate_returns_valid delivered

theorem guard_rejects_alias : select "protected/./secret" = none := rfl

end CWE.PathEquivalenceExamples
