import Vulnology.CWE.ParentPaths
import Vulnology.CWE.CWE30DirectoryParentBackslash

namespace CWE.DirectoryParentExamples

open ParentPathSyntax PathExamples

def withGrammar (backslashes : Bool) (parent : ParentPathInput String Location Location) :
    DirectoryParentInput String Location Location where
  parent := parent
  approvedName := fun _ separator name =>
    NormalName separator name ∧ '/' ∉ name ∧ (backslashes = true → '\\' ∉ name)
  normalBinding := fun _ _ _ h => h.1

abbrev inputs (backslashes : Bool) := withGrammar backslashes (ParentPathExamples.inputs backslashes)
abbrev guarded (backslashes : Bool) := withGrammar backslashes (ParentPathExamples.guarded backslashes)
abbrev startOnly (backslashes : Bool) := withGrammar backslashes (ParentPathExamples.startOnly backslashes)

theorem slash_directory_escape : DirectoryParentSlashTraversal (inputs false) "sub/dir/../../../secret" := by
  refine ⟨trivial, ⟨"sub/dir/".toList, .slash, "../../secret".toList⟩,
    "sub/dir/../../../secret", ["secret"], rfl, ?_, ?_, ?_⟩
  · exact ⟨"sub".toList, "dir".toList,
      by dsimp [inputs, withGrammar, NormalName, Separator.character]; decide, rfl⟩
  · refine ⟨rfl, ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨⟨rfl, trivial⟩, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [inputs, withGrammar, ParentPathExamples.inputs,
        ParentPathExamples.inputsWith, ParentPathExamples.pathsWith] <;> decide

theorem backslash_directory_escape :
    DirectoryParentBackslashTraversal (inputs true) "sub\\dir\\..\\..\\..\\secret" := by
  refine ⟨trivial, ⟨"sub\\dir\\".toList, .backslash, "..\\..\\secret".toList⟩,
    "sub/dir/../../../secret", ["secret"], rfl, ?_, ?_, ?_⟩
  · exact ⟨"sub".toList, "dir".toList,
      by dsimp [inputs, withGrammar, NormalName, Separator.character]; decide, rfl⟩
  · refine ⟨rfl, ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl, ?_⟩
    exact ⟨by decide, by decide, rfl⟩
  · refine ⟨⟨rfl, trivial⟩, rfl, ?_, rfl, ?_⟩ <;>
      dsimp [inputs, withGrammar, ParentPathExamples.inputs,
        ParentPathExamples.inputsWith, ParentPathExamples.pathsWith] <;> decide

theorem start_only_misses_directory_slash :
    DirectoryParentSlashTraversal (startOnly false) "sub/dir/../../../secret" := by
  rcases slash_directory_escape with ⟨scope, occurrence, path, target, delimiter, context, applied, escape⟩
  exact ⟨scope, occurrence, path, target, delimiter, context, applied, ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

theorem start_only_misses_directory_backslash :
    DirectoryParentBackslashTraversal (startOnly true) "sub\\dir\\..\\..\\..\\secret" := by
  rcases backslash_directory_escape with ⟨scope, occurrence, path, target, delimiter, context, applied, escape⟩
  exact ⟨scope, occurrence, path, target, delimiter, context, applied, ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

theorem empty_is_not_directory (backslashes input separator) :
    ¬ (inputs backslashes).approvedName input separator [] := fun h => h.1.1 rfl

theorem parent_is_not_directory (backslashes input separator) :
    ¬ (inputs backslashes).approvedName input separator ['.', '.'] := fun h => h.1.2.2.1 rfl

theorem own_separator_splits_directory (backslashes input separator) :
    ¬ (inputs backslashes).approvedName input separator ['a', separator.character, 'b'] := by
  intro h
  exact h.1.2.2.2 (by simp)

theorem unix_backslash_can_be_directory_data :
    (inputs false).approvedName "request" .slash "dir\\name".toList := by
  dsimp [inputs, withGrammar, NormalName, Separator.character]
  decide

theorem windows_backslash_is_not_directory_data :
    ¬ (inputs true).approvedName "request" .slash "dir\\name".toList := by
  intro h
  exact h.2.2 rfl (by decide)

theorem safe_parent_excludes_directory_forms (backslashes input) :
    ¬ DirectoryParentSlashTraversal (guarded backslashes) input ∧
    ¬ DirectoryParentBackslashTraversal (guarded backslashes) input := by
  have safe := ParentPathExamples.guarded_all_forms_safe backslashes input
  exact ⟨fun h => safe.2.1 (directoryParentSlash_implies_slashDotDotSlashTraversal h),
    fun h => safe.2.2.2 (directoryParentBackslash_implies_backslashDotDotBackslashTraversal h)⟩

theorem unsupported_backslash_excludes_directory_form (input) :
    ¬ DirectoryParentBackslashTraversal (inputs false) input :=
  fun h => ParentPathExamples.unsupported_delimiter_has_no_effect input
    (backslashDotDotBackslash_implies_dotDotBackslashTraversal
      (directoryParentBackslash_implies_backslashDotDotBackslashTraversal h))

end CWE.DirectoryParentExamples
