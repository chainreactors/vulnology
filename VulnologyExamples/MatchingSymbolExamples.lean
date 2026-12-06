import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE155MatchingSymbols

/-! A domain-neutral token matcher: active * accepts any number of code units,
active ? accepts one. Literal markers only match themselves. Every candidate in
the approved domain is tested; this is not a filesystem or external regex engine. -/
namespace CWE.MatchingSymbolExamples

def accepts (pattern : List (SyntaxToken Nat)) (candidate : List Nat) : Bool :=
  match pattern, candidate with
  | [], [] => true
  | [], _ => false
  | .syntax 42 :: rest, value =>
    accepts rest value || match value with
      | [] => false
      | _ :: tail => accepts (.syntax 42 :: rest) tail
  | .syntax 63 :: rest, _ :: tail => accepts rest tail
  | .literal value :: rest, next :: tail => value == next && accepts rest tail
  | .syntax value :: rest, next :: tail => value == next && accepts rest tail
  | _ :: _, [] => false
termination_by pattern.length + candidate.length
 decreasing_by all_goals simp_wf; all_goals omega

def select (domain : List (List Nat)) (pattern : List (SyntaxToken Nat)) : List (List Nat) :=
  domain.filter (accepts pattern)

def exactSelection (domain : List (List Nat)) (input : List Nat) : List (List Nat) :=
  domain.filter (fun candidate => input == candidate)

def observationsFrom (offset : Nat) (effect : MatchEffect (List Nat)) :
    List (SyntaxToken Nat) → List (SyntaxUse Nat (MatchEffect (List Nat)))
  | [] => []
  | .syntax 42 :: rest => ⟨⟨[42], offset⟩, effect⟩ :: observationsFrom (offset + 1) effect rest
  | .syntax 63 :: rest => ⟨⟨[63], offset⟩, effect⟩ :: observationsFrom (offset + 1) effect rest
  | _ :: rest => observationsFrom (offset + 1) effect rest

def observe (domain : List (List Nat)) (wire : List (SyntaxToken Nat)) :
    SyntaxObservation Nat (MatchEffect (List Nat)) :=
  ⟨observationsFrom 0 ⟨domain, select domain wire⟩ wire, wire.length⟩

abbrev elements (domain : List (List Nat)) (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) (List (List Nat)) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = some (select domain wire)
    acceptable := fun input selected => selected = exactSelection domain input }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (observe domain wire).uses ≠ []
  intended := fun input outcome => outcome = some (exactSelection domain input)

def model (domain : List (List Nat)) (render : List Nat → List (SyntaxToken Nat)) :
    MatchingSymbols (List Nat) (List (SyntaxToken Nat)) (List (List Nat)) Nat (List Nat) where
  observed := {
    elements := elements domain render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = some (select domain wire) ∧ observation = observe domain wire }
  mustNeutralize := fun _ _ => True

theorem quoted_matches (input candidate : List Nat) :
    accepts (SyntaxToken.quoted input) candidate = (input == candidate) := by
  induction input generalizing candidate with
  | nil => cases candidate <;> simp [SyntaxToken.quoted, accepts]
  | cons value rest ih =>
    cases candidate with
    | nil => simp [SyntaxToken.quoted, accepts]
    | cons next tail =>
      simp only [SyntaxToken.quoted] at ih ⊢
      simp [accepts, ih]

theorem quoted_select (input : List Nat) (domain : List (List Nat)) :
    select domain (SyntaxToken.quoted input) = exactSelection domain input := by
  have predicate : accepts (SyntaxToken.quoted input) = (fun candidate => input == candidate) :=
    funext (quoted_matches input)
  simp only [select, exactSelection, predicate]

theorem quoted_excludes_special_elements (domain : List (List Nat)) (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements domain SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (congrArg some (quoted_select input domain))

theorem quoted_all_safe (domain) (input) :
    ¬ ImproperMatchingSymbolNeutralization (model domain SyntaxToken.quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements domain input)

def domain : List (List Nat) := [[7], [7, 8], [7, 8, 9], [42], [63]]

theorem exposes {input} (use : SyntaxUse Nat (MatchEffect (List Nat)))
    (present : use ∈ (observe domain (SyntaxToken.raw input)).uses)
    (valid : use.fragment.Valid (observe domain (SyntaxToken.raw input)).extent)
    (special : (observe domain (SyntaxToken.raw input)).uses ≠ [])
    (changed : select domain (SyntaxToken.raw input) ≠ exactSelection domain input) :
    ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) input :=
  ⟨trivial, trivial, SyntaxToken.raw input, some (select domain (SyntaxToken.raw input)),
    observe domain (SyntaxToken.raw input), ⟨rfl, special, rfl, fun h => changed (Option.some.inj h)⟩,
    ⟨rfl, rfl, rfl⟩, use, present, valid, trivial⟩

theorem star_changes : ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [7, 42] := by
  apply exposes ⟨⟨[42], 1⟩, ⟨domain, [[7], [7, 8], [7, 8, 9]]⟩⟩ <;> simp [TokenSpan.Valid, observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, accepts]

theorem question_changes : ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [7, 63] := by
  apply exposes ⟨⟨[63], 1⟩, ⟨domain, [[7, 8]]⟩⟩ <;> simp [TokenSpan.Valid, observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, accepts]

theorem star_matches_zero_or_more :
    select domain (SyntaxToken.raw [7, 42]) = [[7], [7, 8], [7, 8, 9]] := by simp [observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, SyntaxToken.quoted, accepts]

theorem question_matches_exactly_one : select domain (SyntaxToken.raw [7, 63]) = [[7, 8]] := by simp [observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, SyntaxToken.quoted, accepts]

theorem quoted_marker_matches_itself : select domain (SyntaxToken.quoted [42]) = [[42]] := by simp [observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, SyntaxToken.quoted, accepts]

theorem no_selected_candidates_not_failure :
    ¬ ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [99, 42] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  apply changed
  change some _ = some _
  simp [select, domain, SyntaxToken.raw, exactSelection, accepts]

theorem same_selection_not_failure :
    ¬ ImproperMatchingSymbolNeutralization (model [[42]] SyntaxToken.raw) [42] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  apply changed
  change some _ = some _
  simp [select, domain, SyntaxToken.raw, exactSelection, accepts]

theorem wrong_selection_not_observed :
    (⟨⟨[42], 1⟩, ⟨domain, [[42]]⟩⟩ : SyntaxUse Nat (MatchEffect (List Nat))) ∉
      (observe domain (SyntaxToken.raw [7, 42])).uses := by simp [observe, observationsFrom, select, exactSelection, domain, SyntaxToken.raw, SyntaxToken.quoted, accepts]

abbrev permitted := { model domain SyntaxToken.raw with mustNeutralize := fun _ _ => False }

theorem permitted_matching_not_failure (input) : ¬ ImproperMatchingSymbolNeutralization permitted input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, required⟩
  exact required

end CWE.MatchingSymbolExamples
