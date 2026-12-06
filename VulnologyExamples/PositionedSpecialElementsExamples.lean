import VulnologyExamples.NeutralizationExamples
import Vulnology.CWE.CWE165MultipleInternalSpecialElements

/-! Reuse the existing token parser and encoders. The three renderers preserve
source order; the approved trace checks the same source/output index, the
actual output and its actual changed interpretation. -/
namespace CWE.PositionedElementExamples

open NeutralizationExamples

inductive Mode where
  | raw | quoted | quoteFirst
  deriving DecidableEq

def render (mode : Mode) (input : List Nat) : List Symbol :=
  match mode with
  | .raw => raw input
  | .quoted => quoted input
  | .quoteFirst => match input with
    | [] => []
    | first :: rest => .literal first :: raw rest

def model (mode : Mode) : PositionedSpecialElements (List Nat) (List Symbol) (List (List Nat)) Nat where
  elements := elements (render mode)
  source := id
  specialToken := fun _ token => token = 0
  unneutralized := fun input position wire outcome => input[position]? = some 0 ∧
    wire[position]? = some .separator ∧ SpecialElementChange (elements (render mode)) input wire outcome
  originBinding := fun _ _ _ _ h => ⟨0, h.1, rfl⟩
  changeBinding := fun _ _ _ _ h => h.2.2

theorem changed_at {mode input position}
    (origin : input[position]? = some 0)
    (forwarded : (render mode input)[position]? = some .separator)
    (changed : parse (render mode input) ≠ [input]) :
    (model mode).unneutralized input position (render mode input) (some (parse (render mode input))) :=
  ⟨origin, forwarded, rfl, List.mem_of_getElem? forwarded, rfl,
    fun same => changed (Option.some.inj same)⟩

theorem exposes {mode location minimum input position} {positions : List Nat}
    (distinct : positions.Nodup) (count : minimum ≤ positions.length)
    (located : ∀ index ∈ positions, (model mode).SpecialAt input index ∧ location input index)
    (selected : position ∈ positions) (origin : input[position]? = some 0)
    (forwarded : (render mode input)[position]? = some .separator)
    (changed : parse (render mode input) ≠ [input]) :
    (model mode).Failure location minimum input :=
  ⟨trivial, trivial, positions, render mode input, some (parse (render mode input)), distinct, count,
    located, position, selected, changed_at origin forwarded changed⟩

theorem leading_element_changes : LeadingSpecialElementNeutralization (model .raw) [0, 7] := by
  apply exposes (positions := [0]) (position := 0)
  · decide
  · decide
  · intro index member
    have equal : index = 0 := by simpa using member
    subst index
    refine ⟨⟨0, rfl, rfl⟩, ?_⟩
    change ∀ token ∈ ([] : List Nat), token = 0
    decide
  · decide
  · rfl
  · rfl
  · decide

theorem multiple_leading_elements_change : MultipleLeadingSpecialElementNeutralization (model .raw) [0, 0, 7] := by
  apply exposes (positions := [0, 1]) (position := 1)
  · decide
  · decide
  · intro index member
    have choices : index = 0 ∨ index = 1 := by simpa using member
    rcases choices with rfl | rfl
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([] : List Nat), token = 0
      decide
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([0] : List Nat), token = 0
      decide
  · decide
  · rfl
  · rfl
  · decide

theorem trailing_element_changes : TrailingSpecialElementNeutralization (model .raw) [7, 0] := by
  apply exposes (positions := [1]) (position := 1)
  · decide
  · decide
  · intro index member
    have equal : index = 1 := by simpa using member
    subst index
    refine ⟨⟨0, rfl, rfl⟩, ?_⟩
    change ∀ token ∈ ([] : List Nat), token = 0
    decide
  · decide
  · rfl
  · rfl
  · decide

theorem multiple_trailing_elements_change : MultipleTrailingSpecialElementNeutralization (model .raw) [7, 0, 0] := by
  apply exposes (positions := [1, 2]) (position := 1)
  · decide
  · decide
  · intro index member
    have choices : index = 1 ∨ index = 2 := by simpa using member
    rcases choices with rfl | rfl
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([0] : List Nat), token = 0
      decide
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([] : List Nat), token = 0
      decide
  · decide
  · rfl
  · rfl
  · decide

theorem internal_element_changes : InternalSpecialElementNeutralization (model .raw) [7, 0, 8] := by
  apply exposes (positions := [1]) (position := 1)
  · decide
  · decide
  · intro index member
    have equal : index = 1 := by simpa using member
    subst index
    exact ⟨⟨0, rfl, rfl⟩, ⟨⟨7, by decide, (by decide : (7 : Nat) ≠ 0)⟩,
      ⟨8, by decide, (by decide : (8 : Nat) ≠ 0)⟩⟩⟩
  · decide
  · rfl
  · rfl
  · decide

theorem nonconsecutive_internal_elements_change :
    MultipleInternalSpecialElementNeutralization (model .raw) [7, 0, 8, 0, 9] := by
  apply exposes (positions := [1, 3]) (position := 3)
  · decide
  · decide
  · intro index member
    have choices : index = 1 ∨ index = 3 := by simpa using member
    rcases choices with rfl | rfl
    · exact ⟨⟨0, rfl, rfl⟩, ⟨⟨7, by decide, (by decide : (7 : Nat) ≠ 0)⟩,
        ⟨9, by decide, (by decide : (9 : Nat) ≠ 0)⟩⟩⟩
    · exact ⟨⟨0, rfl, rfl⟩, ⟨⟨7, by decide, (by decide : (7 : Nat) ≠ 0)⟩,
        ⟨9, by decide, (by decide : (9 : Nat) ≠ 0)⟩⟩⟩
  · decide
  · rfl
  · rfl
  · decide

theorem quoting_first_is_insufficient :
    MultipleLeadingSpecialElementNeutralization (model .quoteFirst) [0, 0, 7] := by
  apply exposes (positions := [0, 1]) (position := 1)
  · decide
  · decide
  · intro index member
    have choices : index = 0 ∨ index = 1 := by simpa using member
    rcases choices with rfl | rfl
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([] : List Nat), token = 0
      decide
    · refine ⟨⟨0, rfl, rfl⟩, ?_⟩
      change ∀ token ∈ ([0] : List Nat), token = 0
      decide
  · decide
  · rfl
  · rfl
  · decide

theorem first_original_can_be_neutralized :
    ¬ (model .quoteFirst).unneutralized [0, 0, 7] 0 (render .quoteFirst [0, 0, 7])
      (some (parse (render .quoteFirst [0, 0, 7]))) := by
  intro h
  cases h.2.1

theorem quoted_all_locations_safe (input location minimum) :
    ¬ (model .quoted).Failure location minimum input :=
  neutralizedFlow_excludes_positionedSpecialElementsFailure (quoted_excludes_special_elements input) _ _

theorem duplicate_position_is_not_a_second_occurrence (position : Nat) :
    ¬ ([position, position] : List Nat).Nodup := by simp

theorem internal_source_position_is_not_leading : ¬ (model .raw).Leading [7, 0, 8] 1 := by
  intro h
  exact (by decide : (7 : Nat) ≠ 0) (h 7 (by decide))

theorem internal_source_position_is_not_trailing : ¬ (model .raw).Trailing [7, 0, 8] 1 := by
  intro h
  exact (by decide : (8 : Nat) ≠ 0) (h 8 (by decide))

theorem outside_source_has_no_origin :
    ¬ (model .raw).unneutralized [0, 7] 2 (raw [0, 7]) (some (parse (raw [0, 7]))) := by
  intro h
  cases h.1

abbrev missingTrace : PositionedSpecialElements (List Nat) (List Symbol) (List (List Nat)) Nat :=
  { model .raw with
    unneutralized := fun _ _ _ _ => False
    originBinding := fun _ _ _ _ h => False.elim h
    changeBinding := fun _ _ _ _ h => False.elim h }

theorem missing_trace_cannot_claim_location (input location minimum) :
    ¬ missingTrace.Failure location minimum input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, trace⟩
  exact trace

end CWE.PositionedElementExamples
