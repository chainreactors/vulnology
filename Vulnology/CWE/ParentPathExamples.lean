import Vulnology.Mod.PathRestriction
import Vulnology.CWE.CWE29BackslashDotDotBackslash

namespace CWE.ParentPathExamples

open ParentPathSyntax PathExamples

/-- Explicit example grammar: UNIX slash or both Windows separators. -/
def prepare (backslashes : Bool) (input : String) : String :=
  String.mk (input.toList.map fun character => if backslashes && character == '\\' then '/' else character)

def actualToken (backslashes : Bool) (occurrence : Occurrence) : Prop :=
  (occurrence.separator = .slash ∨ backslashes = true) ∧
  (occurrence.before = [] ∨ occurrence.before.getLast? = some '/' ∨
    (backslashes = true ∧ occurrence.before.getLast? = some '\\'))

def select (backslashes : Bool) (base : Location) (input : String) : Option Location :=
  confine base (resolve base (prepare backslashes input))

def pathsWith (backslashes : Bool) (admitted : String → Prop) : PathRestriction String Location Location :=
  { PathExamples.paths with
    reference := { PathExamples.paths.reference with
      supplied := fun input path => path = prepare backslashes input ∧ admitted input
      uses := fun input path target => path = prepare backslashes input ∧ admitted input ∧ target = resolve root path }
    externallyConstructed := fun input path => path = prepare backslashes input }

def inputsWith (backslashes : Bool) (admitted : String → Prop) : ParentPathInput String Location Location where
  restriction := pathsWith backslashes admitted
  source := id
  constructs := fun input original path => original = input ∧ path = prepare backslashes original
  applied := fun input occurrence path target =>
    occurrence.render = input ∧ actualToken backslashes occurrence ∧ path = prepare backslashes input ∧
      (pathsWith backslashes admitted).parentTraversal input path target
  sourceBinding := fun _ _ _ _ h => h.1
  constructionBinding := fun _ _ _ _ h => ⟨rfl, h.2.2.1⟩
  navigationBinding := fun _ _ _ _ h => h.2.2.2

abbrev inputs (backslashes : Bool) := inputsWith backslashes (fun _ => True)
abbrev guarded (backslashes : Bool) := inputsWith backslashes (fun input => ∃ target, select backslashes root input = some target)
abbrev startOnly (backslashes : Bool) := inputsWith backslashes (fun input =>
  ['.', '.', if backslashes then '\\' else '/'].isPrefixOf input.toList = false)

theorem slash_parent_escape : DotDotSlashTraversal (inputs false) "../secret" := by
  refine ⟨trivial, ⟨[], .slash, "secret".toList⟩, "../secret", ["secret"], rfl, trivial,
    ⟨rfl, ⟨Or.inl rfl, Or.inl rfl⟩, rfl, ?_⟩, ?_⟩
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨⟨rfl, trivial⟩, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide⟩

theorem internal_slash_escape : SlashDotDotSlashTraversal (inputs false) "sub/../../secret" := by
  refine ⟨trivial, ⟨"sub/".toList, .slash, "../secret".toList⟩, "sub/../../secret", ["secret"], rfl, rfl,
    ⟨rfl, ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, rfl, ?_⟩, ?_⟩
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨⟨rfl, trivial⟩, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide⟩

theorem backslash_parent_escape : DotDotBackslashTraversal (inputs true) "..\\secret" := by
  refine ⟨trivial, ⟨[], .backslash, "secret".toList⟩, "../secret", ["secret"], rfl, trivial,
    ⟨rfl, ⟨Or.inr rfl, Or.inl rfl⟩, rfl, ?_⟩, ?_⟩
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨⟨rfl, trivial⟩, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide⟩

theorem internal_backslash_escape : BackslashDotDotBackslashTraversal (inputs true) "sub\\..\\..\\secret" := by
  refine ⟨trivial, ⟨"sub\\".toList, .backslash, "..\\secret".toList⟩, "sub/../../secret", ["secret"], rfl, rfl,
    ⟨rfl, ⟨Or.inr rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl, ?_⟩, ?_⟩
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨⟨rfl, trivial⟩, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide⟩

theorem start_only_misses_slash : SlashDotDotSlashTraversal (startOnly false) "sub/../../secret" := by
  rcases internal_slash_escape with ⟨scope, occurrence, path, target, delimiter, context, applied, escape⟩
  exact ⟨scope, occurrence, path, target, delimiter, context, applied,
    ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

theorem start_only_misses_backslash : BackslashDotDotBackslashTraversal (startOnly true) "sub\\..\\..\\secret" := by
  rcases internal_backslash_escape with ⟨scope, occurrence, path, target, delimiter, context, applied, escape⟩
  exact ⟨scope, occurrence, path, target, delimiter, context, applied,
    ⟨⟨escape.1.1, rfl⟩, escape.2⟩⟩

theorem start_only_blocks_leading_slash : ¬ DotDotSlashTraversal (startOnly false) "../secret" := by
  rintro ⟨_, _, _, _, _, _, _, escape⟩
  exact Bool.noConfusion escape.1.2

theorem start_only_blocks_leading_backslash : ¬ DotDotBackslashTraversal (startOnly true) "..\\secret" := by
  rintro ⟨_, _, _, _, _, _, _, escape⟩
  exact Bool.noConfusion escape.1.2

theorem slash_spelling_remains_supported_on_windows : DotDotSlashTraversal (inputs true) "../secret" := by
  refine ⟨trivial, ⟨[], .slash, "secret".toList⟩, "../secret", ["secret"], rfl, trivial,
    ⟨rfl, ⟨Or.inl rfl, Or.inl rfl⟩, rfl, ?_⟩, ?_⟩
  · exact ⟨by decide, by decide, rfl⟩
  · exact ⟨⟨rfl, trivial⟩, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide, rfl, by dsimp [inputs, inputsWith, pathsWith]; decide⟩

theorem unsupported_delimiter_has_no_effect (input : String) : ¬ DotDotBackslashTraversal (inputs false) input := by
  rintro ⟨_, occurrence, _, _, delimiter, _, applied, _⟩
  rcases applied.2.1.1 with slash | supported
  · rw [delimiter] at slash
    cases slash
  · cases supported

theorem normalization_does_not_change_original_slash :
    ¬ DotDotBackslashTraversal (inputs true) "../secret" := by
  intro h
  have present := parentInputTraversal_separator_occurs_in_source h
  exact (by decide : '\\' ∉ "../secret".toList) present

theorem normalization_does_not_change_original_backslash :
    ¬ DotDotSlashTraversal (inputs true) "..\\secret" := by
  intro h
  have present := parentInputTraversal_separator_occurs_in_source h
  exact (by decide : '/' ∉ "..\\secret".toList) present

theorem original_occurrence_is_bound {backslashes admitted input occurrence path target}
    (applied : (inputsWith backslashes admitted).applied input occurrence path target) :
    occurrence.render = input := applied.1

theorem lexical_dots_inside_name_are_not_navigation :
    ¬ (inputs true).applied "file../secret" ⟨"file".toList, .slash, "secret".toList⟩ "file../secret" ["secret"] := by
  intro applied
  have boundary := applied.2.1.2
  rcases boundary with empty | slash | ⟨_, backslash⟩
  · cases empty
  · cases slash
  · cases backslash

theorem different_input_cannot_supply_occurrence :
    ¬ (inputs false).applied "../other" ⟨[], .slash, "secret".toList⟩ "../other" ["other"] := by
  intro applied
  have same := original_occurrence_is_bound applied
  exact (by decide : ("../secret" : String) ≠ "../other") same

theorem guarded_paths_safe (backslashes input) : ¬ PathTraversal (guarded backslashes).restriction input := by
  rintro ⟨_, path, target, supplied, _, _, resolved, outside⟩
  rcases supplied with ⟨pathEqual, returned, delivered⟩
  have same : target = resolve root path := resolved
  have checked := confine_returns_beneath delivered
  change select backslashes root input = some returned at delivered
  unfold select confine at delivered
  split at delivered
  · have returnedEqual := Option.some.inj delivered
    rw [pathEqual] at same
    exact outside (same.symm ▸ returnedEqual ▸ checked)
  · cases delivered

theorem guarded_all_forms_safe (backslashes input) :
    ¬ DotDotSlashTraversal (guarded backslashes) input ∧
    ¬ SlashDotDotSlashTraversal (guarded backslashes) input ∧
    ¬ DotDotBackslashTraversal (guarded backslashes) input ∧
    ¬ BackslashDotDotBackslashTraversal (guarded backslashes) input := by
  have safe := safePathRestriction_excludes_parentInputTraversal (guarded_paths_safe backslashes input)
  exact ⟨safe .slash _, safe .slash _, safe .backslash _, safe .backslash _⟩

theorem harmless_parent_stays_confined : ¬ DotDotSlashTraversal (inputs false) "sub/../file" := by
  intro h
  rcases parentInputTraversal_implies_relativePathTraversal h with ⟨_, path, target, escape, _⟩
  have pathEqual : path = "sub/../file" := escape.1.1
  have resolved : target = resolve root path := escape.2.2.2.1
  rw [pathEqual] at resolved
  have targetEqual : target = ["file", "sandbox"] := resolved
  apply escape.2.2.2.2
  rw [targetEqual]
  change beneath root ["file", "sandbox"]
  decide

/-- This is an intentionally wrong guard on the pre-canonicalization target. -/
def preCanonicalSelect (backslashes : Bool) (base : Location) (input : String) : Option Location :=
  if beneath base (resolve base input) then some (resolve base (prepare backslashes input)) else none

theorem pre_canonical_guard_checks_wrong_target :
    preCanonicalSelect true root "..\\secret" = some ["secret"] ∧ ¬ beneath root ["secret"] := by
  exact ⟨rfl, by decide⟩

theorem post_canonical_guard_rejects_escape : select true root "..\\secret" = none := rfl

theorem select_returns_confined {backslashes base input returned}
    (delivered : select backslashes base input = some returned) : beneath base returned :=
  confine_returns_beneath delivered

end CWE.ParentPathExamples
