import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext
import Vulnology.CWE.CWE31MultipleInternalBackslash

namespace CWE.MultipleParentExamples

open ParentPathSyntax PathExamples

def withBoundary (backslashes : Bool) (parent : ParentPathInput String Location Location) :
    MultipleParentInput String Location Location where
  directory := DirectoryParentExamples.withGrammar backslashes parent
  boundary := fun _ before => before = [] ∨ before.getLast? = some '/' ∨
    (backslashes = true ∧ before.getLast? = some '\\')

abbrev inputs (backslashes : Bool) := withBoundary backslashes (ParentPathExamples.inputs backslashes)
abbrev guarded (backslashes : Bool) := withBoundary backslashes (ParentPathExamples.guarded backslashes)
abbrev startOnly (backslashes : Bool) := withBoundary backslashes (ParentPathExamples.startOnly backslashes)

def run (separator : Separator) (count : Nat) : Run := ⟨[], "dir".toList, separator, count, "secret".toList⟩

theorem slash_multiple_escape : MultipleInternalSlashTraversal (inputs false) "dir/../../secret" := by
  refine ⟨trivial, run .slash 2, 0, "dir/../../secret", ["secret"], rfl, by decide, by decide,
    Or.inl rfl, ?_, ?_, ?_⟩
  · dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, run, NormalName, Separator.character]
    decide
  · refine ⟨rfl, ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨⟨rfl, trivial⟩, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, ParentPathExamples.inputs,
        ParentPathExamples.inputsWith, ParentPathExamples.pathsWith] <;> decide

theorem backslash_multiple_escape : MultipleInternalBackslashTraversal (inputs true) "dir\\..\\..\\secret" := by
  refine ⟨trivial, run .backslash 2, 0, "dir/../../secret", ["secret"], rfl, by decide, by decide,
    Or.inl rfl, ?_, ?_, ?_⟩
  · dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, run, NormalName, Separator.character]
    decide
  · refine ⟨rfl, ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨⟨rfl, trivial⟩, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, ParentPathExamples.inputs,
        ParentPathExamples.inputsWith, ParentPathExamples.pathsWith] <;> decide

theorem start_only_misses_slash : MultipleInternalSlashTraversal (startOnly false) "dir/../../secret" := by
  rcases slash_multiple_escape with ⟨scope, run, index, path, target, delimiter, count, within, boundary, name, applied, escape⟩
  exact ⟨scope, run, index, path, target, delimiter, count, within, boundary, name, applied,
    ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

theorem start_only_misses_backslash : MultipleInternalBackslashTraversal (startOnly true) "dir\\..\\..\\secret" := by
  rcases backslash_multiple_escape with ⟨scope, run, index, path, target, delimiter, count, within, boundary, name, applied, escape⟩
  exact ⟨scope, run, index, path, target, delimiter, count, within, boundary, name, applied,
    ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

def eraseOne (separator : Separator) (input : String) : String :=
  String.mk (DataTransform.eraseFirst (parentStep separator) input.toList)

def construct (backslashes : Bool) (separator : Separator) (input : String) : String :=
  ParentPathExamples.prepare backslashes (eraseOne separator input)

def erasedParent (backslashes : Bool) (separator : Separator) : ParentPathInput String Location Location where
  restriction := PathExamples.paths.reindex (construct backslashes separator)
  source := id
  constructs := fun input original path => original = input ∧ path = construct backslashes separator input
  applied := fun input original path target => original.render = input ∧ ∃ current,
    ErasedBefore (parentStep separator) original current ∧
    current.render = eraseOne separator input ∧ ParentPathExamples.actualToken backslashes current ∧
    path = construct backslashes separator input ∧ PathExamples.paths.parentTraversal path path target
  sourceBinding := fun _ _ _ _ h => h.1
  constructionBinding := by
    rintro _ _ _ _ ⟨_, current, _, _, _, constructed, _⟩
    exact ⟨rfl, constructed⟩
  navigationBinding := by
    rintro _ _ _ _ ⟨_, current, _, _, _, constructed, parent⟩
    simpa only [constructed] using parent

abbrev erased (backslashes : Bool) (separator : Separator) :=
  withBoundary backslashes (erasedParent backslashes separator)

def erasedGuardedParent (backslashes : Bool) (separator : Separator) : ParentPathInput String Location Location :=
  { erasedParent backslashes separator with
    restriction := { (erasedParent backslashes separator).restriction with
      reference := ((PathExamples.guarded root).reindex (construct backslashes separator)).reference } }

abbrev erasedGuarded (backslashes : Bool) (separator : Separator) :=
  withBoundary backslashes (erasedGuardedParent backslashes separator)

def select (backslashes : Bool) (separator : Separator) (base : Location) (input : String) : Option Location :=
  ParentPathExamples.select backslashes base (eraseOne separator input)

theorem select_returns_confined {backslashes separator base input returned}
    (delivered : select backslashes separator base input = some returned) : beneath base returned :=
  ParentPathExamples.select_returns_confined delivered

theorem erase_slash_preserves_later_occurrence :
    ErasedBefore (parentStep .slash) ((run .slash 3).occurrence 1) ((run .slash 2).occurrence 0) := by
  refine ⟨by decide, rfl, ?_, rfl, rfl⟩
  exact ⟨"dir/".toList, [], rfl, rfl⟩

theorem erase_backslash_preserves_later_occurrence :
    ErasedBefore (parentStep .backslash) ((run .backslash 3).occurrence 1) ((run .backslash 2).occurrence 0) := by
  refine ⟨by decide, rfl, ?_, rfl, rfl⟩
  exact ⟨"dir\\".toList, [], rfl, rfl⟩

theorem erase_does_not_preserve_removed_occurrence :
    ¬ ErasedBefore (parentStep .slash) ((run .slash 3).occurrence 0) ((run .slash 2).occurrence 0) := by
  intro transfer
  have shorter := transfer.before_shorter
  exact Nat.lt_irrefl 4 shorter

theorem one_removal_misses_slash : MultipleInternalSlashTraversal (erased false .slash) "dir/../../../secret" := by
  refine ⟨trivial, run .slash 3, 1, "dir/../../secret", ["secret"], rfl, by decide, by decide,
    Or.inl rfl, ?_, ?_, ?_⟩
  · dsimp [erased, withBoundary, DirectoryParentExamples.withGrammar, run, NormalName, Separator.character]
    decide
  · refine ⟨rfl, (run .slash 2).occurrence 0, erase_slash_preserves_later_occurrence, rfl,
      ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [erased, withBoundary, DirectoryParentExamples.withGrammar, erasedParent, PathRestriction.reindex] <;> decide

theorem one_removal_misses_backslash :
    MultipleInternalBackslashTraversal (erased true .backslash) "dir\\..\\..\\..\\secret" := by
  refine ⟨trivial, run .backslash 3, 1, "dir/../../secret", ["secret"], rfl, by decide, by decide,
    Or.inl rfl, ?_, ?_, ?_⟩
  · dsimp [erased, withBoundary, DirectoryParentExamples.withGrammar, run, NormalName, Separator.character]
    decide
  · refine ⟨rfl, (run .backslash 2).occurrence 0, erase_backslash_preserves_later_occurrence, rfl,
      ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [erased, withBoundary, DirectoryParentExamples.withGrammar, erasedParent, PathRestriction.reindex] <;> decide

theorem too_few_components_not_multiple : ¬ 2 ≤ (run .slash 1).count := by decide

theorem mixed_separator_boundary :
    MultipleInternalSlashTraversal (inputs true) "sub\\dir/../../../secret" := by
  refine ⟨trivial, ⟨"sub\\".toList, "dir".toList, .slash, 3, "secret".toList⟩, 0,
    "sub/dir/../../../secret", ["secret"], rfl, by decide, by decide,
    Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_, ?_⟩
  · dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, NormalName, Separator.character]
    decide
  · refine ⟨rfl, ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨⟨rfl, trivial⟩, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [inputs, withBoundary, DirectoryParentExamples.withGrammar, ParentPathExamples.inputs,
        ParentPathExamples.inputsWith, ParentPathExamples.pathsWith] <;> decide

theorem guarded_all_forms_safe (backslashes input) :
    ¬ MultipleInternalSlashTraversal (guarded backslashes) input ∧
    ¬ MultipleInternalBackslashTraversal (guarded backslashes) input := by
  have safe := ParentPathExamples.guarded_all_forms_safe backslashes input
  exact ⟨fun h => safe.2.1 (multipleInternalSlash_implies_slashDotDotSlashTraversal h),
    fun h => safe.2.2.2 (multipleInternalBackslash_implies_backslashDotDotBackslashTraversal h)⟩

theorem erased_guarded_all_forms_safe (backslashes separator input) :
    ¬ MultipleInternalSlashTraversal (erasedGuarded backslashes separator) input ∧
    ¬ MultipleInternalBackslashTraversal (erasedGuarded backslashes separator) input := by
  have safe : ¬ PathTraversal (erasedGuardedParent backslashes separator).restriction input :=
    PathExamples.guarded_all_paths_safe root (construct backslashes separator input)
  have excludes := safePathRestriction_excludes_parentInputTraversal safe
  exact ⟨fun h => excludes .slash _ (multipleInternalSlash_implies_slashDotDotSlashTraversal h),
    fun h => excludes .backslash _ (multipleInternalBackslash_implies_backslashDotDotBackslashTraversal h)⟩

theorem harmless_multiple_stays_confined :
    ¬ MultipleInternalSlashTraversal (inputs false) "outer/dir/../../file" := by
  intro h
  rcases multipleParentTraversal_implies_precededParent h with ⟨_, occurrence, path, target, _, _, _, escape⟩
  have pathEqual : path = "outer/dir/../../file" := escape.1.1
  have resolved : target = resolve root path := escape.2.2.2.1
  rw [pathEqual] at resolved
  have targetEqual : target = ["file", "sandbox"] := resolved
  apply escape.2.2.2.2
  rw [targetEqual]
  change beneath root ["file", "sandbox"]
  decide

theorem unsupported_backslash_no_escape (input) : ¬ MultipleInternalBackslashTraversal (inputs false) input :=
  fun h => ParentPathExamples.unsupported_delimiter_has_no_effect input
    (backslashDotDotBackslash_implies_dotDotBackslashTraversal
      (multipleInternalBackslash_implies_backslashDotDotBackslashTraversal h))

end CWE.MultipleParentExamples
