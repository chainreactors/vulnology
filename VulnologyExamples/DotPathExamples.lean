import Vulnology.CWE.RelativePathFragment
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.ParentPaths
import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE35DoubledTripleDotSlash

namespace CWE.DotPathExamples

open PathExamples

def dotBodyWith (backslashes : Bool) (fragment : PathFragment) : Prop :=
  (fragment.value = "...".toList ∨ fragment.value = "....".toList) ∧
  (fragment.before = [] ∨ fragment.before.getLast? = some '/' ∨
    (backslashes = true ∧ fragment.before.getLast? = some '\\')) ∧
  (fragment.after = [] ∨ fragment.after.head? = some '/' ∨
    (backslashes = true ∧ fragment.after.head? = some '\\'))

abbrev dotBody := dotBodyWith true
abbrev slashDotBody := dotBodyWith false

def patternBody (pattern : List Char) (fragment : PathFragment) : Prop :=
  fragment.before = [] ∧ fragment.value = pattern

def literalReplacement (fragment : PathFragment) : String :=
  String.mk (fragment.before ++ "ordinary".toList ++ fragment.after)

def inputs (transform : String → String) (enabled : PathFragment → Prop) : RelativePathInput String Location Location where
  restriction := PathExamples.paths.reindex transform
  source := id
  constructs := fun input original path => original = input ∧ path = transform input
  applied := fun input fragment path target => fragment.render = input ∧ enabled fragment ∧
    path = transform input ∧ PathExamples.paths.parentTraversal path path target ∧
    beneath root (resolve root (transform (literalReplacement fragment)))
  sourceBinding := fun _ _ _ _ h => h.1
  constructionBinding := fun _ _ _ _ h => ⟨rfl, h.2.2.1⟩
  navigationBinding := by
    rintro _ _ _ _ ⟨_, _, constructed, parent, _⟩
    simpa only [constructed] using parent

def guarded (transform : String → String) (enabled : PathFragment → Prop) : RelativePathInput String Location Location :=
  { inputs transform enabled with
    restriction := { (inputs transform enabled).restriction with
      reference := ((PathExamples.guarded root).reindex transform).reference } }

def joinParts : List (List Char) → List Char
  | [] => []
  | [part] => part
  | part :: rest => part ++ '/' :: joinParts rest

/-- An explicitly approved historical grammar, not a default Windows claim. -/
def legacyComponent : List Char → List (List Char)
  | ['.', '.', '.'] => List.replicate 2 ['.', '.']
  | ['.', '.', '.', '.'] => List.replicate 3 ['.', '.']
  | component => [component]

def legacyConstruct (input : String) : String :=
  String.mk (joinParts ((slashComponents (ParentPathExamples.prepare true input).toList).flatMap legacyComponent))

def stripCurrent (input : List Char) : List Char := DataTransform.eraseFirst ['.', '/'] input
def stripCurrentTwice (input : List Char) : List Char := stripCurrent (stripCurrent input)
def stripParentTwice (input : List Char) : List Char :=
  TransformationExamples.stripParent (TransformationExamples.stripParent input)
def stripDotPair (input : List Char) : List Char := DataTransform.eraseFirst ['.', '.'] input

def textTransform (transform : List Char → List Char) (input : String) : String := String.mk (transform input.toList)

abbrev legacy := inputs legacyConstruct dotBody
abbrev tripleCollapse := inputs (textTransform stripCurrent) slashDotBody
abbrev quadCollapse := inputs (textTransform stripCurrentTwice) slashDotBody
abbrev doubledCollapse := inputs (textTransform TransformationExamples.stripParent) (patternBody "....//".toList)
abbrev pairCollapse := inputs (textTransform stripDotPair) (patternBody "....//".toList)
abbrev nestedCollapse := inputs (textTransform stripParentTwice) (patternBody ".../...//".toList)

theorem traversal_witness {transform : String → String} {enabled : PathFragment → Prop}
    {input : String} {fragment : PathFragment} {path : String} {target : Location}
    {form : List Char → Prop}
    (classified : form fragment.value) (original : fragment.render = input) (recognized : enabled fragment)
    (constructed : path = transform input) (parent : PathExamples.paths.parentTraversal path path target)
    (replacementConfined : beneath root (resolve root (transform (literalReplacement fragment))))
    (special : target ≠ path :: root) (outside : ¬ beneath root target) :
    (inputs transform enabled).Traversal form input := by
  exact ⟨trivial, fragment, path, target, classified, ⟨original, recognized, constructed, parent, replacementConfined⟩,
    constructed, constructed, special, parent.2.2, outside⟩

theorem native_triple : TripleDotTraversal legacy ".../secret" := by
  apply traversal_witness (fragment := ⟨[], "...".toList, "/secret".toList⟩) (path := "../../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem native_quad : MultipleDotTraversal legacy "....\\secret" := by
  apply traversal_witness (fragment := ⟨[], "....".toList, "\\secret".toList⟩) (path := "../../../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem collapsed_triple : TripleDotTraversal tripleCollapse "...//secret" := by
  apply traversal_witness (fragment := ⟨[], "...".toList, "//secret".toList⟩) (path := "../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem collapsed_quad : MultipleDotTraversal quadCollapse "....///secret" := by
  apply traversal_witness (fragment := ⟨[], "....".toList, "///secret".toList⟩) (path := "../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨Or.inr rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem collapsed_doubled : DoubledDotDotSlashTraversal doubledCollapse "....//secret" := by
  apply traversal_witness (fragment := ⟨[], "....//".toList, "secret".toList⟩) (path := "../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨rfl, rfl⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem collapsed_dot_pair : DoubledDotDotSlashTraversal pairCollapse "....//secret" := by
  apply traversal_witness (fragment := ⟨[], "....//".toList, "secret".toList⟩) (path := "..//secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨rfl, rfl⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem collapsed_nested : DoubledTripleDotSlashTraversal nestedCollapse ".../...//secret" := by
  apply traversal_witness (fragment := ⟨[], ".../...//".toList, "secret".toList⟩) (path := "../secret") (target := ["secret"])
  · rfl
  · rfl
  · exact ⟨rfl, rfl⟩
  · rfl
  · exact ⟨by decide, by decide, rfl⟩
  · decide
  · decide
  · decide

theorem nested_stages :
    textTransform TransformationExamples.stripParent ".../...//secret" = "....//secret" ∧
      textTransform stripParentTwice ".../...//secret" = "../secret" := ⟨rfl, rfl⟩

theorem triple_substring_is_not_a_whole_quad_component :
    ¬ dotBody ⟨[], "...".toList, "./secret".toList⟩ := by
  dsimp [dotBody, dotBodyWith]
  decide

theorem native_expansion_is_not_deletion :
    ¬ List.Sublist (legacyConstruct ".../secret").toList ".../secret".toList := by
  intro sublist
  have length := sublist.length_le
  have longer : (legacyConstruct ".../secret").toList.length > ".../secret".toList.length := by decide
  omega

abbrev directoryFilter (transform : List Char → List Char) :=
  TransformationExamples.filtering transform (fun output => beneath root (resolve root (String.mk output)))

theorem collapse_witness {transform : List Char → List Char} {input : List Char}
    (sublist : List.Sublist (transform input) input) (changed : input ≠ transform input)
    (outside : ¬ beneath root (resolve root (String.mk (transform input)))) :
    UnsafeDataCollapse (directoryFilter transform) input :=
  ⟨trivial, rfl, ⟨sublist, changed⟩, outside⟩

theorem triple_filter_collapses : UnsafeDataCollapse (directoryFilter stripCurrent) "...//secret".toList :=
  collapse_witness (DataTransform.eraseFirst_sublist _ _) (by decide) (by decide)

theorem quad_filter_collapses : UnsafeDataCollapse (directoryFilter stripCurrentTwice) "....///secret".toList := by
  apply collapse_witness
  · exact (DataTransform.eraseFirst_sublist _ _).trans (DataTransform.eraseFirst_sublist _ _)
  · decide
  · decide

theorem doubled_filter_collapses :
    UnsafeDataCollapse (directoryFilter TransformationExamples.stripParent) "....//secret".toList :=
  collapse_witness (DataTransform.eraseFirst_sublist _ _) (by decide) (by decide)

theorem pair_filter_collapses : UnsafeDataCollapse (directoryFilter stripDotPair) "....//secret".toList :=
  collapse_witness (DataTransform.eraseFirst_sublist _ _) (by decide) (by decide)

theorem nested_filter_collapses : UnsafeDataCollapse (directoryFilter stripParentTwice) ".../...//secret".toList := by
  apply collapse_witness
  · exact (DataTransform.eraseFirst_sublist _ _).trans (DataTransform.eraseFirst_sublist _ _)
  · decide
  · decide

theorem native_parent_counts : legacyConstruct ".../secret" = "../../secret" ∧
    legacyConstruct "..../secret" = "../../../secret" := ⟨rfl, rfl⟩

theorem collapsed_duplicate_separators : resolve root "..//secret" = resolve root "../secret" := rfl

theorem confined_construction_excludes {transform : String → String} {enabled : PathFragment → Prop}
    {input : String} (confined : beneath root (resolve root (transform input))) (form : List Char → Prop) :
    ¬ (inputs transform enabled).Traversal form input := by
  rintro ⟨_, _, path, target, _, _, escape⟩
  have constructed : path = transform input := escape.1
  have resolved : target = resolve root path := escape.2.2.2.1
  rw [constructed] at resolved
  exact escape.2.2.2.2 (resolved.symm ▸ confined)

theorem literal_triple_safe : ¬ TripleDotTraversal (inputs id dotBody) ".../secret" :=
  confined_construction_excludes (by decide) _

theorem literal_quad_safe : ¬ MultipleDotTraversal (inputs id dotBody) "....//secret" :=
  confined_construction_excludes (by decide) _

theorem literal_doubled_safe :
    ¬ DoubledDotDotSlashTraversal (inputs id (patternBody "....//".toList)) "....//secret" :=
  confined_construction_excludes (by decide) _

theorem nested_intermediate_not_escape :
    ¬ DoubledTripleDotSlashTraversal
      (inputs (textTransform TransformationExamples.stripParent) (patternBody ".../...//".toList)) ".../...//secret" :=
  confined_construction_excludes (by decide) _

theorem wrong_source_cannot_supply_fragment :
    ¬ legacy.applied ".../other" ⟨[], "...".toList, "/secret".toList⟩ "../../other" ["other"] := by
  intro applied
  exact (by decide : (".../secret" : String) ≠ ".../other") applied.1

theorem nested_intermediate_not_unsafe_collapse :
    ¬ UnsafeDataCollapse (directoryFilter TransformationExamples.stripParent) ".../...//secret".toList := by
  intro h
  exact h.2.2.2 (by decide)

theorem guarded_all_forms_safe (transform enabled input) :
    ¬ TripleDotTraversal (guarded transform enabled) input ∧
    ¬ MultipleDotTraversal (guarded transform enabled) input ∧
    ¬ DoubledDotDotSlashTraversal (guarded transform enabled) input ∧
    ¬ DoubledTripleDotSlashTraversal (guarded transform enabled) input := by
  have safe : ¬ PathTraversal (guarded transform enabled).restriction input :=
    PathExamples.guarded_all_paths_safe root (transform input)
  have excludes := safePathRestriction_excludes_relativeFragmentTraversal safe
  exact ⟨excludes _, excludes _, excludes _, excludes _⟩

def select (transform : String → String) (base : Location) (input : String) : Option Location :=
  confine base (resolve base (transform input))

theorem select_returns_confined {transform base input returned}
    (delivered : select transform base input = some returned) : beneath base returned :=
  confine_returns_beneath delivered

end CWE.DotPathExamples
