import Vulnology.CWE.PathFragment
import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.ParentPaths
import VulnologyExamples.ValidationExamples
import Vulnology.CWE.CWE55SingleDotDirectory

/-! Explicit component/API grammar, reusing the existing resolver. It accepts
redundant separators; this does not model arbitrary OS file-type checks. -/
namespace CWE.PathSpellingExamples

open PathExamples PathSpellingSyntax

def resolve (backslashes : Bool) (name : String) : Location :=
  PathEquivalenceExamples.resolve (ParentPathExamples.prepare backslashes name)

abbrev intended := PathEquivalenceExamples.intended

def specialFragment (backslashes : Bool) (fragment : PathFragment) : Prop :=
  fragment.value.all (fun character => character == '/' || character == '.' ||
    (backslashes && character == '\\')) = true ∧
    resolve backslashes fragment.render ≠ fragment.render :: root

def model (backslashes : Bool) (gate : String → Bool) (enforced : Bool) : PathSpellingInput String Location where
  reference := {
    inScope := fun _ => True
    supplied := fun input name => name = input
    resolves := fun _ name target => target = resolve backslashes name
    intended := fun _ => intended
    uses := fun _ _ _ => False }
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun input => some (gate input) }
  scopeBinding := fun _ => Iff.rfl
  source := id
  constructs := fun input original name => original = input ∧ name = input
  admitted := fun input name => name = input ∧ (enforced = false ∨ gate input = true)
  admissionBinding := fun _ _ h => h.1
  applied := fun input fragment name target => fragment.render = input ∧ name = input ∧
    specialFragment backslashes fragment ∧ target = resolve backslashes input
  sourceBinding := fun _ _ _ _ h => h.1
  constructionBinding := fun _ _ _ _ h => ⟨rfl, h.2.1⟩
  resolutionBinding := by
    intro _ _ _ _ h
    rw [h.2.1]
    exact h.2.2.2

abbrev vulnerable (backslashes) := model backslashes PathEquivalenceExamples.spellingGate true
abbrev guarded (backslashes) := model backslashes (fun name => decide (intended (resolve backslashes name))) true
abbrev ignored (backslashes) := model backslashes (fun name => decide (intended (resolve backslashes name))) false

def trailingSlash : PathFragment := ⟨"protected/secret".toList, ['/'], []⟩
def leadingSlashes : PathFragment := ⟨[], ['/', '/'], "sandbox/protected/secret".toList⟩
def internalSlashes : PathFragment := ⟨"protected".toList, ['/', '/'], "secret".toList⟩
def trailingSlashes : PathFragment := ⟨"protected/secret".toList, ['/', '/'], []⟩
def internalBackslashes : PathFragment := ⟨"protected".toList, ['\\', '\\'], "secret".toList⟩
def trailingBackslash : PathFragment := ⟨"protected\\secret".toList, ['\\'], []⟩
def dotDirectory : PathFragment := ⟨"protected".toList, ['/', '.', '/'], "secret".toList⟩

theorem exposes_form {backslashes gate enforced form fragment}
    (shape : form fragment) (special : specialFragment backslashes fragment)
    (outside : ¬ intended (resolve backslashes fragment.render))
    (admitted : enforced = false ∨ gate fragment.render = true) :
    (model backslashes gate enforced).Failure form fragment.render :=
  ⟨⟨trivial, trivial, trivial⟩, fragment, fragment.render, resolve backslashes fragment.render,
    shape, ⟨rfl, rfl, special, rfl⟩, ⟨rfl, admitted⟩, outside⟩

theorem trailing_slash_bypass : TrailingSlashPathInput (vulnerable false) "protected/secret/" := by
  apply exposes_form (fragment := trailingSlash)
  · exact ⟨by decide, rfl, 1, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem leading_slashes_bypass : MultipleLeadingSlashPathInput (vulnerable false) "//sandbox/protected/secret" := by
  apply exposes_form (fragment := leadingSlashes)
  · exact ⟨rfl, by decide, 2, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem internal_slashes_bypass : MultipleInternalSlashPathInput (vulnerable false) "protected//secret" := by
  apply exposes_form (fragment := internalSlashes)
  · exact ⟨by decide, by decide, 2, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem trailing_slashes_bypass : MultipleTrailingSlashPathInput (vulnerable false) "protected/secret//" := by
  apply exposes_form (fragment := trailingSlashes)
  · exact ⟨by decide, rfl, 2, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem internal_backslashes_bypass : MultipleInternalBackslashPathInput (vulnerable true) "protected\\\\secret" := by
  apply exposes_form (fragment := internalBackslashes)
  · exact ⟨by decide, by decide, 2, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem trailing_backslash_bypass : TrailingBackslashPathInput (vulnerable true) "protected\\secret\\" := by
  apply exposes_form (fragment := trailingBackslash)
  · exact ⟨by decide, rfl, 1, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem dot_directory_bypass : SingleDotDirectoryPathInput (vulnerable false) "protected/./secret" := by
  apply exposes_form (fragment := dotDirectory)
  · rfl
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inr rfl

theorem required_property_iff {backslashes gate enforced input} :
    (model backslashes gate enforced).validation.property input ↔ intended (resolve backslashes input) := by
  constructor
  · intro valid
    exact valid input (resolve backslashes input) ⟨rfl, rfl⟩ rfl
  · rintro valid name target ⟨_, rfl⟩ rfl
    exact valid

theorem checked_correctly (backslashes enforced input) :
    (model backslashes (fun name => decide (intended (resolve backslashes name))) enforced).validation.Correct input := by
  refine ⟨decide (intended (resolve backslashes input)), rfl, ?_⟩
  exact decide_eq_true_iff.trans required_property_iff.symm

theorem guarded_all_forms_safe (backslashes input form) : ¬ (guarded backslashes).Failure form input := by
  apply correctEnforcedValidation_excludes_pathSpellingFailure (checked_correctly _ _ _)
  intro _ admitted
  rcases admitted.2 with impossible | accepted
  · cases impossible
  · exact congrArg some accepted

theorem ignored_rejection_bypasses : TrailingSlashPathInput (ignored false) "protected/secret/" := by
  apply exposes_form (fragment := trailingSlash)
  · exact ⟨by decide, rfl, 1, by decide, rfl⟩
  · dsimp [specialFragment]; decide
  · exact fun h => h rfl
  · exact Or.inl rfl

theorem ignored_check_itself_is_correct :
    ¬ ImproperInputValidation (ignored false).validation "protected/secret/" :=
  correctValidation_excludes_improperInputValidation (checked_correctly _ _ _)

theorem no_completed_use_required (backslashes gate enforced input) :
    ¬ IncorrectlyResolvedReference (model backslashes gate enforced).reference input := by
  rintro ⟨_, _, _, _, _, used, _⟩
  exact used

theorem harmless_public_path : ¬ TrailingSlashPathInput (vulnerable false) "public/file/" := by
  rintro ⟨_, _, _, target, _, applied, _, outside⟩
  have same : target = resolve false "public/file/" := applied.2.2.2
  apply outside
  change target ≠ PathEquivalenceExamples.protectedObject
  rw [same]
  decide

theorem unsupported_backslash_is_not_applied :
    ¬ (vulnerable false).applied "protected\\\\secret" internalBackslashes "protected\\\\secret" ["secret", "protected", "sandbox"] := by
  intro applied
  cases applied.2.2.1.1

theorem different_source_cannot_supply_span :
    ¬ (vulnerable false).applied "protected/other/" trailingSlash "protected/other/" ["other", "protected", "sandbox"] := by
  intro applied
  exact (by decide : trailingSlash.render ≠ "protected/other/") applied.1

theorem one_slash_is_not_multiple : ¬ Leading '/' 2 ⟨[], ['/'], "sandbox/protected/secret".toList⟩ := by
  rintro ⟨_, _, count, lower, same⟩
  have size := congrArg List.length same
  simp only [List.length_cons, List.length_nil, List.length_replicate] at size
  omega

def select (backslashes : Bool) (name : String) : Option Location :=
  DataTransform.transformThenValidate (resolve backslashes) intended name

theorem select_returns_intended {backslashes name returned} (delivered : select backslashes name = some returned) :
    intended returned := DataTransform.transformThenValidate_returns_valid delivered

theorem select_rejects_alias : select false "protected/secret/" = none := rfl

end CWE.PathSpellingExamples
