import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE48InternalSpace

/-! Explicit approved interpretations, not a claim about arbitrary filesystems.
Component parsing, source spans, validation and output guards are reused. -/
namespace CWE.PathCharacterExamples

open PathExamples PathSpellingSyntax

inductive Mode where
  | trailingDot | internalDot | trailingSpace | leadingSpace | internalSpace | literal
  deriving DecidableEq, BEq

def trimEnd (character : Char) (text : List Char) : List Char :=
  (text.reverse.dropWhile (fun current => current == character)).reverse

def removeDots (text : List Char) : List Char := text.filter (fun current => current != '.')

def interpret (mode : Mode) (text : List Char) : List Char :=
  match mode with
  | .trailingDot => trimEnd '.' text
  | .internalDot => removeDots text
  | .trailingSpace => trimEnd ' ' text
  | .leadingSpace => text.dropWhile (fun current => current == ' ')
  | .internalSpace => text.filter (fun current => current != ' ')
  | .literal => text

def constructed (mode : Mode) (raw : String) : String := String.mk (interpret mode raw.toList)
def resolve (mode : Mode) (raw : String) : Location := PathEquivalenceExamples.resolve (constructed mode raw)
abbrev intended := PathEquivalenceExamples.intended

def model (mode : Mode) (gate : String → Bool) : PathSpellingInput String Location where
  reference := {
    inScope := fun _ => True
    supplied := fun input name => name = constructed mode input
    resolves := fun _ name target => target = PathEquivalenceExamples.resolve name
    intended := fun _ => intended
    uses := fun _ _ _ => False }
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun input => some (gate input) }
  scopeBinding := fun _ => Iff.rfl
  source := id
  constructs := fun input original name => original = input ∧ name = constructed mode input
  admitted := fun input name => name = constructed mode input ∧ gate input = true
  admissionBinding := fun _ _ h => h.1
  applied := fun input fragment name target => fragment.render = input ∧ name = constructed mode input ∧
    name = String.mk (fragment.before ++ fragment.after) ∧ name ≠ input ∧
      target = PathEquivalenceExamples.resolve name
  sourceBinding := fun _ _ _ _ h => h.1
  constructionBinding := fun _ _ _ _ h => ⟨rfl, h.2.1⟩
  resolutionBinding := fun _ _ _ _ h => h.2.2.2.2

abbrev vulnerable (mode) := model mode PathEquivalenceExamples.spellingGate
abbrev guarded (mode) := model mode (fun raw => decide (intended (resolve mode raw)))

def trailingDot : PathFragment := ⟨"protected/secret".toList, ['.'], []⟩
def trailingDots : PathFragment := ⟨"protected/secret".toList, ['.', '.', '.', '.'], []⟩
def internalDot : PathFragment := ⟨"protected/se".toList, ['.'], "cret".toList⟩
def internalDots : PathFragment := ⟨"protected/se".toList, ['.', '.', '.'], "cret".toList⟩
def trailingSpace : PathFragment := ⟨"protected/secret".toList, [' '], []⟩
def leadingSpace : PathFragment := ⟨[], [' '], "protected/secret".toList⟩
def internalSpace : PathFragment := ⟨"protected/se".toList, [' '], "cret".toList⟩

theorem exposes_form {mode gate form fragment}
    (shape : form fragment)
    (erased : constructed mode fragment.render = String.mk (fragment.before ++ fragment.after))
    (changed : constructed mode fragment.render ≠ fragment.render)
    (outside : ¬ intended (resolve mode fragment.render))
    (accepted : gate fragment.render = true) :
    (model mode gate).Failure form fragment.render :=
  ⟨⟨trivial, trivial, trivial⟩, fragment, constructed mode fragment.render, resolve mode fragment.render,
    shape, ⟨rfl, rfl, erased, changed, rfl⟩, ⟨rfl, accepted⟩, outside⟩

theorem trailing_dot_bypass : TrailingDotPathInput (vulnerable .trailingDot) "protected/secret." := by
  apply exposes_form (fragment := trailingDot)
  · exact ⟨by decide, rfl, 1, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem trailing_dots_bypass : MultipleTrailingDotPathInput (vulnerable .trailingDot) "protected/secret...." := by
  apply exposes_form (fragment := trailingDots)
  · exact ⟨by decide, rfl, 4, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem internal_dot_bypass : InternalDotPathInput (vulnerable .internalDot) "protected/se.cret" := by
  apply exposes_form (fragment := internalDot)
  · exact ⟨by decide, by decide, 1, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem internal_dots_bypass : MultipleInternalDotPathInput (vulnerable .internalDot) "protected/se...cret" := by
  apply exposes_form (fragment := internalDots)
  · exact ⟨by decide, by decide, 3, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem trailing_space_bypass : TrailingSpacePathInput (vulnerable .trailingSpace) "protected/secret " := by
  apply exposes_form (fragment := trailingSpace)
  · exact ⟨by decide, rfl, 1, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem leading_space_bypass : LeadingSpacePathInput (vulnerable .leadingSpace) " protected/secret" := by
  apply exposes_form (fragment := leadingSpace)
  · exact ⟨rfl, by decide, 1, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem internal_space_bypass : InternalSpacePathInput (vulnerable .internalSpace) "protected/se cret" := by
  apply exposes_form (fragment := internalSpace)
  · exact ⟨by decide, by decide, 1, by decide, rfl⟩
  · rfl
  · decide
  · exact fun h => h rfl
  · rfl

theorem required_property_iff {mode gate raw} :
    (model mode gate).validation.property raw ↔ intended (resolve mode raw) := by
  constructor
  · intro valid
    exact valid (constructed mode raw) (resolve mode raw) ⟨rfl, rfl⟩ rfl
  · rintro valid name target ⟨_, rfl⟩ rfl
    exact valid

theorem guarded_all_forms_safe (mode raw form) : ¬ (guarded mode).Failure form raw := by
  apply correctEnforcedValidation_excludes_pathSpellingFailure
  · refine ⟨decide (intended (resolve mode raw)), rfl, ?_⟩
    exact decide_eq_true_iff.trans required_property_iff.symm
  · intro _ admitted
    exact congrArg some admitted.2

theorem literal_characters_are_not_exploits (raw form) : ¬ (vulnerable .literal).Failure form raw := by
  rintro ⟨_, _, name, _, _, applied, _⟩
  have same : name = raw := applied.2.1
  exact applied.2.2.2.1 same

theorem selected_fragment_is_actually_removed {mode gate raw fragment name target}
    (applied : (model mode gate).applied raw fragment name target) :
    name = String.mk (fragment.before ++ fragment.after) ∧ name ≠ raw :=
  ⟨applied.2.2.1, applied.2.2.2.1⟩

theorem wrong_source_cannot_supply_fragment :
    ¬ (vulnerable .internalDot).applied "protected/other" internalDot "protected/other" ["other", "protected", "sandbox"] := by
  intro applied
  exact (by decide : internalDot.render ≠ "protected/other") applied.1

theorem nonbreaking_space_is_preserved :
    constructed .internalSpace "protected/se cret" = "protected/se cret" := rfl

theorem other_change_cannot_impersonate_selected_dot :
    ¬ (vulnerable .internalSpace).applied "protected/se.cret "
      ⟨"protected/se".toList, ['.'], "cret ".toList⟩ "protected/se.cret" ["se.cret", "protected", "sandbox"] := by
  intro applied
  have erased := selected_fragment_is_actually_removed applied
  exact (by decide : ("protected/se.cret" : String) ≠ "protected/secret ") erased.1

theorem one_dot_is_not_multiple : ¬ Internal '.' 2 internalDot := by
  rintro ⟨_, _, count, lower, same⟩
  have size := congrArg List.length same
  change 1 = (List.replicate count '.').length at size
  rw [List.length_replicate] at size
  omega

theorem trailing_dot_is_not_internal : ¬ Internal '.' 1 trailingDot := fun h => h.2.1 rfl

theorem public_filename_is_safe : ¬ InternalDotPathInput (vulnerable .internalDot) "public/report.txt" := by
  rintro ⟨_, _, name, target, _, applied, _, outside⟩
  have spelling : name = constructed .internalDot "public/report.txt" := applied.2.1
  have resolved : target = PathEquivalenceExamples.resolve name := applied.2.2.2.2
  apply outside
  change target ≠ PathEquivalenceExamples.protectedObject
  rw [resolved, spelling]
  decide

theorem no_completed_use_required (mode gate raw) :
    ¬ IncorrectlyResolvedReference (model mode gate).reference raw := by
  rintro ⟨_, _, _, _, _, used, _⟩
  exact used

def select (mode : Mode) (raw : String) : Option Location :=
  DataTransform.transformThenValidate (resolve mode) intended raw

theorem select_returns_intended {mode raw returned} (delivered : select mode raw = some returned) :
    intended returned := DataTransform.transformThenValidate_returns_valid delivered

theorem guard_rejects_internal_dot : select .internalDot "protected/se.cret" = none := rfl
theorem guard_rejects_trailing_space : select .trailingSpace "protected/secret " = none := rfl
theorem guard_preserves_literal_dot : select .literal "protected/se.cret" = some ["se.cret", "protected", "sandbox"] := rfl

end CWE.PathCharacterExamples
