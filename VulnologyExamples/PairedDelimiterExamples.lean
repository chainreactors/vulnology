import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan
import Vulnology.CWE.CWE157PairedDelimiters

/-! Executable nested-group grammar. Codes 0/1 become begin/end syntax under
raw encoding and remain data under literal encoding. A stack records actual
group mates and unmatched ends; the interpreter constructs nested entities.
No concrete programming language or external byte parser is assumed. -/
namespace CWE.PairedDelimiterExamples

inductive Token where
  | literal (value : Nat)
  | beginGroup | endGroup
  deriving DecidableEq

inductive Entity where
  | datum (value : Nat)
  | group (children : List Entity)

def scan : List Token → List (List Entity) → List Entity → Option (List Entity)
  | [], [], current => some current.reverse
  | [], _ :: _, _ => none
  | .literal value :: rest, stack, current => scan rest stack (.datum value :: current)
  | .beginGroup :: rest, stack, current => scan rest (current :: stack) []
  | .endGroup :: _, [], _ => none
  | .endGroup :: rest, parent :: stack, current => scan rest stack (.group current.reverse :: parent)

def parse (wire : List Token) : Option (List Entity) := scan wire [] []

def raw (input : List Nat) : List Token := input.map fun value =>
  if value = 0 then .beginGroup else if value = 1 then .endGroup else .literal value

def quoted (input : List Nat) : List Token := input.map Token.literal

def opening (position : Nat) : TokenSpan Nat := ⟨[0], position⟩
def closing (position : Nat) : TokenSpan Nat := ⟨[1], position⟩

def observeFrom (offset : Nat) (stack : List Nat) : List Token → List (GroupUse Nat)
  | [] => stack.map fun position => ⟨some (opening position), none⟩
  | .literal _ :: rest => observeFrom (offset + 1) stack rest
  | .beginGroup :: rest => observeFrom (offset + 1) (offset :: stack) rest
  | .endGroup :: rest => match stack with
    | [] => ⟨none, some (closing offset)⟩ :: observeFrom (offset + 1) [] rest
    | position :: parents => ⟨some (opening position), some (closing offset)⟩ ::
      observeFrom (offset + 1) parents rest

def observe (wire : List Token) : GroupObservation Nat := ⟨observeFrom 0 [] wire, wire.length⟩

abbrev rule : PairedDelimiterRule Nat where
  opening := [0]
  closing := [1]
  openingNonempty := by decide
  closingNonempty := by decide

abbrev elements (render : List Nat → List Token) : SpecialElementFlow (List Nat) (List Token) (List Entity) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = parse wire
    acceptable := fun input meaning => meaning = input.map Entity.datum }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => Token.beginGroup ∈ wire ∨ Token.endGroup ∈ wire
  intended := fun input outcome => outcome = some (input.map Entity.datum)

def model (render : List Nat → List Token) : PairedDelimiters (List Nat) (List Token) (List Entity) Nat where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = parse wire ∧ observation = observe wire }
  rule := fun _ _ => rule
  mustNeutralize := fun _ _ => True

theorem quoted_scan (input : List Nat) (current : List Entity) :
    scan (quoted input) [] current = some (current.reverse ++ input.map Entity.datum) := by
  induction input generalizing current with
  | nil => simp [quoted, scan]
  | cons value rest ih =>
    change scan (quoted rest) [] (.datum value :: current) = _
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

theorem quoted_preserves_entities (input : List Nat) : parse (quoted input) = some (input.map Entity.datum) := by
  exact quoted_scan input []

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (quoted_preserves_entities input)

theorem quoted_all_safe (input) : ¬ PairedDelimiterNeutralization (model quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements input)

theorem exposes {input} (use : GroupUse Nat)
    (present : use ∈ (observe (raw input)).uses)
    (valid : use.Valid (observe (raw input)).extent)
    (matching : use.Matches rule)
    (special : Token.beginGroup ∈ raw input ∨ Token.endGroup ∈ raw input)
    (changed : parse (raw input) ≠ some (input.map Entity.datum)) :
    PairedDelimiterNeutralization (model raw) input :=
  ⟨trivial, trivial, raw input, parse (raw input), observe (raw input),
    ⟨rfl, special, rfl, changed⟩, ⟨rfl, rfl, rfl⟩, use, present, valid, matching, trivial⟩

theorem balanced_group_changes : PairedDelimiterNeutralization (model raw) [0, 7, 1] := by
  apply exposes ⟨some (opening 0), some (closing 2)⟩
  · decide
  · constructor <;> intro ending equal <;> cases equal <;> exact ⟨by decide, by decide⟩
  · exact Or.inl ⟨opening 0, rfl, rfl⟩
  · exact Or.inl (by decide)
  · simp [parse, raw, scan]

theorem nested_groups_change : PairedDelimiterNeutralization (model raw) [0, 7, 0, 8, 1, 9, 1] := by
  apply exposes ⟨some (opening 2), some (closing 4)⟩
  · decide
  · constructor <;> intro ending equal <;> cases equal <;> exact ⟨by decide, by decide⟩
  · exact Or.inl ⟨opening 2, rfl, rfl⟩
  · exact Or.inl (by decide)
  · simp [parse, raw, scan]

theorem unmatched_open_changes : PairedDelimiterNeutralization (model raw) [0, 7] := by
  apply exposes ⟨some (opening 0), none⟩
  · decide
  · constructor
    · intro ending equal; cases equal; exact ⟨by decide, by decide⟩
    · intro ending equal; cases equal
  · exact Or.inl ⟨opening 0, rfl, rfl⟩
  · exact Or.inl (by decide)
  · simp [parse, raw, scan]

theorem unmatched_close_changes : PairedDelimiterNeutralization (model raw) [7, 1] := by
  apply exposes ⟨none, some (closing 1)⟩
  · decide
  · constructor
    · intro ending equal; cases equal
    · intro ending equal; cases equal; exact ⟨by decide, by decide⟩
  · exact Or.inr ⟨closing 1, rfl, rfl⟩
  · exact Or.inr (by decide)
  · simp [parse, raw, scan]

theorem nested_tree : parse (raw [0, 7, 0, 8, 1, 9, 1]) =
    some [.group [.datum 7, .group [.datum 8], .datum 9]] := rfl

theorem ordinary_data_safe : ¬ PairedDelimiterNeutralization (model raw) [7, 8] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, _, produced, special, _⟩
  have producedWire : wire = raw [7, 8] := produced
  subst wire
  change Token.beginGroup ∈ [Token.literal 7, Token.literal 8] ∨
    Token.endGroup ∈ [Token.literal 7, Token.literal 8] at special
  simp at special

abbrev permitted := { model raw with mustNeutralize := fun _ _ => False }

theorem permitted_group_not_a_failure (input) : ¬ PairedDelimiterNeutralization permitted input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, required⟩
  exact required

abbrev missingObservation := { model raw with observed := {
  elements := elements raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ PairedDelimiterNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

theorem nonexistent_group_not_matched : ¬ (GroupUse.mk none none : GroupUse Nat).Matches rule := by
  rintro (⟨_, impossible, _⟩ | ⟨_, impossible, _⟩) <;> cases impossible

theorem outside_end_not_valid : ¬ (opening 3).Valid 3 := by
  intro h
  exact (by decide : ¬ (3 + 1 ≤ 3)) h.2

end CWE.PairedDelimiterExamples
