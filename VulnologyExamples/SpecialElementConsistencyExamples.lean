import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE168InconsistentSpecialElements

/-! Two delimiter kinds must nest correctly: 0/1 and 2/3. Two-code reserved
words [10,11]/[12,13] are another spelling of the first kind. The lexer observes
all actual syntax spans before structural recognition; literal values stay data.
This is an approved token grammar, not an external programming language. -/
namespace CWE.SpecialElementConsistencyExamples

def scan : List (SyntaxToken Nat) → List Nat → Bool
  | [], stack => stack.isEmpty
  | .syntax 10 :: .syntax 11 :: rest, stack => scan rest (0 :: stack)
  | .syntax 12 :: .syntax 13 :: rest, 0 :: stack => scan rest stack
  | .syntax 12 :: .syntax 13 :: _, _ => false
  | .syntax 0 :: rest, stack => scan rest (0 :: stack)
  | .syntax 2 :: rest, stack => scan rest (2 :: stack)
  | .syntax 1 :: rest, 0 :: stack => scan rest stack
  | .syntax 3 :: rest, 2 :: stack => scan rest stack
  | .syntax 1 :: _, _ => false
  | .syntax 3 :: _, _ => false
  | _ :: rest, stack => scan rest stack

def values : List (SyntaxToken Nat) → List Nat
  | [] => []
  | .syntax 10 :: .syntax 11 :: rest => values rest
  | .syntax 12 :: .syntax 13 :: rest => values rest
  | .syntax 0 :: rest | .syntax 1 :: rest | .syntax 2 :: rest | .syntax 3 :: rest => values rest
  | token :: rest => token.value :: values rest

def parse (wire : List (SyntaxToken Nat)) : Option (List Nat) :=
  if scan wire [] then some (values wire) else none

def observeFrom (offset : Nat) : List (SyntaxToken Nat) → List (TokenSpan Nat)
  | [] => []
  | .syntax 10 :: .syntax 11 :: rest => ⟨[10, 11], offset⟩ :: observeFrom (offset + 2) rest
  | .syntax 12 :: .syntax 13 :: rest => ⟨[12, 13], offset⟩ :: observeFrom (offset + 2) rest
  | .syntax 0 :: rest => ⟨[0], offset⟩ :: observeFrom (offset + 1) rest
  | .syntax 1 :: rest => ⟨[1], offset⟩ :: observeFrom (offset + 1) rest
  | .syntax 2 :: rest => ⟨[2], offset⟩ :: observeFrom (offset + 1) rest
  | .syntax 3 :: rest => ⟨[3], offset⟩ :: observeFrom (offset + 1) rest
  | _ :: rest => observeFrom (offset + 1) rest

def observe (wire : List (SyntaxToken Nat)) : ElementObservation Nat :=
  ⟨observeFrom 0 wire, wire.length⟩

abbrev elements (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) (List Nat) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = parse wire
    acceptable := fun input meaning => meaning = input }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (observe wire).uses ≠ []
  intended := fun input outcome => outcome = some input

def model (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementConsistency (List Nat) (List (SyntaxToken Nat)) (List Nat) Nat where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = parse wire ∧ observation = observe wire }
  mustAgree := fun input participants => participants = (observe (render input)).uses
  consistent := fun _ participants => scan (SyntaxToken.raw (participants.flatMap TokenSpan.spelling)) [] = true

theorem quoted_scan (input : List Nat) (stack : List Nat) :
    scan (SyntaxToken.quoted input) stack = stack.isEmpty := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    change scan (SyntaxToken.quoted rest) stack = _
    exact ih

theorem quoted_values (input : List Nat) : values (SyntaxToken.quoted input) = input := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    change value :: values (SyntaxToken.quoted rest) = value :: rest
    rw [ih]

theorem quoted_preserves_data (input : List Nat) : parse (SyntaxToken.quoted input) = some input := by
  simp [parse, quoted_scan, quoted_values]

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (quoted_preserves_data input)

theorem quoted_all_safe (input) :
    ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements input)

theorem exposes {input : List Nat}
    (valid : ∀ fragment ∈ (observe (SyntaxToken.raw input)).uses,
      fragment.Valid (observe (SyntaxToken.raw input)).extent)
    (ordered : (observe (SyntaxToken.raw input)).uses.Pairwise (fun left right => left.position < right.position))
    (two : 2 ≤ (observe (SyntaxToken.raw input)).uses.length)
    (inconsistent : scan (SyntaxToken.raw ((observe (SyntaxToken.raw input)).uses.flatMap TokenSpan.spelling)) [] ≠ true)
    (changed : parse (SyntaxToken.raw input) ≠ some input) :
    ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) input := by
  have special : (observe (SyntaxToken.raw input)).uses ≠ [] := by
    intro empty
    rw [empty] at two
    exact (by decide : ¬ (2 ≤ ([] : List (TokenSpan Nat)).length)) two
  exact ⟨trivial, trivial, SyntaxToken.raw input, parse (SyntaxToken.raw input), observe (SyntaxToken.raw input),
    ⟨rfl, special, rfl, changed⟩, ⟨rfl, rfl, rfl⟩, (observe (SyntaxToken.raw input)).uses,
    (fun fragment member => ⟨member, valid fragment member⟩), ordered, two, rfl, inconsistent⟩

theorem wrong_order : ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [1, 7, 0] := by
  apply exposes <;> simp [observe, observeFrom, TokenSpan.Valid, SyntaxToken.raw, scan, parse]

theorem wrong_nesting : ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 1, 3] := by
  apply exposes <;> simp [observe, observeFrom, TokenSpan.Valid, SyntaxToken.raw, scan, parse]

theorem wrong_reserved_word_order :
    ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [12, 13, 7, 10, 11] := by
  apply exposes <;> simp [observe, observeFrom, TokenSpan.Valid, SyntaxToken.raw, scan, parse]

theorem correctly_nested : ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 7, 3, 1] := by
  rintro ⟨_, _, _, _, _, _, _, participants, _, _, _, required, inconsistent⟩
  have actual : participants = (observe (SyntaxToken.raw [0, 2, 7, 3, 1])).uses := required
  subst participants
  exact inconsistent rfl

theorem balanced_can_still_change_meaning :
    ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [0, 7, 1] :=
  ⟨trivial, trivial, SyntaxToken.raw [0, 7, 1], some [7], rfl, by decide, rfl, by decide⟩

theorem single_element_not_inconsistent :
    ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [1] := by
  rintro ⟨_, _, _, _, _, _, _, participants, _, _, two, required, _⟩
  have actual : participants = (observe (SyntaxToken.raw [1])).uses := required
  subst participants
  simp [observe, observeFrom, SyntaxToken.raw] at two

theorem duplicate_position_not_ordered :
    ¬ ([⟨[0], 0⟩, ⟨[1], 0⟩] : List (TokenSpan Nat)).Pairwise (fun left right => left.position < right.position) := by
  simp

theorem reversed_evidence_not_ordered :
    ¬ ([⟨[1], 2⟩, ⟨[0], 0⟩] : List (TokenSpan Nat)).Pairwise (fun left right => left.position < right.position) := by
  simp

abbrev notRequired := { model SyntaxToken.raw with mustAgree := fun _ _ => False }

theorem unrequired_agreement_not_failure (input) : ¬ ImproperInconsistentSpecialElementHandling notRequired input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, required, _⟩
  exact required

abbrev missingObservation := { model SyntaxToken.raw with observed := {
  elements := elements SyntaxToken.raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperInconsistentSpecialElementHandling missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

end CWE.SpecialElementConsistencyExamples
