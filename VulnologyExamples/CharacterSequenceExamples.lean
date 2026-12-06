import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE150CharacterSequences

/-! An executable token machine. ESC + a code decodes that value; %1 enables
raw-zero record separation; ^K clears the current data buffer. A trailing active
ESC fails parsing. All other active codes are ordinary data. Literal tokens never
enter these handlers. This is a token protocol, not an ANSI or shell interpreter. -/
namespace CWE.CharacterSequenceExamples

structure State where
  data : List Nat
  records : List (List Nat)
  separating : Bool
  deriving DecidableEq

def initial : State := ⟨[], [], false⟩

def push (state : State) (value : Nat) : State := { state with data := state.data ++ [value] }

def pushActive (state : State) (value : Nat) : State :=
  if state.separating && value == 0 then
    { state with data := [], records := state.records ++ [state.data] }
  else push state value

structure Run where
  outcome : Option State
  uses : List (SequenceUse Nat State)

def record (fragment : TokenSpan Nat) (effect : SequenceEffect Nat State) (rest : Run) : Run :=
  { rest with uses := ⟨fragment, effect⟩ :: rest.uses }

def runFrom (offset : Nat) (state : State) : List (SyntaxToken Nat) → Run
  | [] => ⟨some state, []⟩
  | .literal value :: rest => runFrom (offset + 1) (push state value) rest
  | [.syntax 27] => ⟨none, [⟨⟨[27], offset⟩, .malformed .escape⟩]⟩
  | .syntax 27 :: next :: rest =>
    let value := next.value
    record ⟨[27, value], offset⟩ (.escape [value])
      (runFrom (offset + 2) (push state value) rest)
  | .syntax 37 :: .syntax 1 :: rest =>
    let after := { state with separating := true }
    record ⟨[37, 1], offset⟩ (.meta state after) (runFrom (offset + 2) after rest)
  | .syntax 94 :: .syntax 75 :: rest =>
    let after := { state with data := [] }
    record ⟨[94, 75], offset⟩ (.control state after) (runFrom (offset + 2) after rest)
  | .syntax value :: rest => runFrom (offset + 1) (pushActive state value) rest

def run (wire : List (SyntaxToken Nat)) : Run := runFrom 0 initial wire

def observe (wire : List (SyntaxToken Nat)) : SequenceObservation Nat State := ⟨(run wire).uses, wire.length⟩

abbrev elements (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) State where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = (run wire).outcome
    acceptable := fun input meaning => meaning = { initial with data := input } }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (run wire).uses ≠ []
  intended := fun input outcome => outcome = some { initial with data := input }

def model (render : List Nat → List (SyntaxToken Nat)) :
    CharacterSequences (List Nat) (List (SyntaxToken Nat)) State Nat State where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = (run wire).outcome ∧ observation = observe wire }
  mustNeutralize := fun _ _ => True

theorem literal_run (input : List Nat) (state : State) (offset : Nat) :
    runFrom offset state (SyntaxToken.quoted input) = ⟨some { state with data := state.data ++ input }, []⟩ := by
  induction input generalizing state offset with
  | nil => simp [SyntaxToken.quoted, runFrom]
  | cons value rest ih =>
    change runFrom (offset + 1) (push state value) (SyntaxToken.quoted rest) = _
    rw [ih]
    simp [push, List.append_assoc]

theorem quoted_preserves_data (input : List Nat) :
    (run (SyntaxToken.quoted input)).outcome = some { initial with data := input } := by
  have parsed := literal_run input initial 0
  simpa [run, initial] using congrArg Run.outcome parsed

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (quoted_preserves_data input)

theorem quoted_all_safe (input) : ¬ ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements input)

theorem exposes {input} (use : SequenceUse Nat State)
    (present : use ∈ (observe (SyntaxToken.raw input)).uses)
    (valid : use.fragment.Valid (observe (SyntaxToken.raw input)).extent)
    (special : (run (SyntaxToken.raw input)).uses ≠ [])
    (changed : (run (SyntaxToken.raw input)).outcome ≠ some { initial with data := input }) :
    ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) input :=
  ⟨trivial, trivial, SyntaxToken.raw input, (run (SyntaxToken.raw input)).outcome,
    observe (SyntaxToken.raw input), ⟨rfl, special, rfl, changed⟩,
      ⟨rfl, rfl, rfl⟩, use, present, valid, trivial⟩

theorem escape_changes : ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 27, 8, 9] := by
  apply exposes ⟨⟨[27, 8], 1⟩, .escape [8]⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem meta_changes : ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 37, 1, 8, 0, 9] := by
  apply exposes ⟨⟨[37, 1], 1⟩, .meta ⟨[7], [], false⟩ ⟨[7], [], true⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem control_changes : ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 94, 75, 8] := by
  apply exposes ⟨⟨[94, 75], 1⟩, .control ⟨[7], [], false⟩ initial⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem no_op_control_still_changes_interpretation :
    ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [94, 75] := by
  apply exposes ⟨⟨[94, 75], 0⟩, .control initial initial⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem malformed_escape_changes : ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 27] := by
  apply exposes ⟨⟨[27], 1⟩, .malformed .escape⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem escape_decoded_data : (run (SyntaxToken.raw [7, 27, 8, 9])).outcome = some ⟨[7, 8, 9], [], false⟩ := rfl

theorem meta_changes_following_parse :
    (run (SyntaxToken.raw [7, 37, 1, 8, 0, 9])).outcome = some ⟨[9], [[7, 8]], true⟩ := rfl

theorem control_clears_buffer : (run (SyntaxToken.raw [7, 94, 75, 8])).outcome = some ⟨[8], [], false⟩ := rfl

theorem ordinary_percent_not_a_sequence :
    ¬ ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [37, 2, 7] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, _, produced, special, _⟩
  have producedWire : wire = SyntaxToken.raw [37, 2, 7] := produced
  subst wire
  exact special rfl

abbrev permitted := { model SyntaxToken.raw with mustNeutralize := fun _ _ => False }

theorem permitted_operation_not_a_failure (input) : ¬ ImproperCharacterSequenceNeutralization permitted input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, required⟩
  exact required

abbrev missingObservation := { model SyntaxToken.raw with observed := {
  elements := elements SyntaxToken.raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperCharacterSequenceNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

abbrev otherWire := { model SyntaxToken.raw with observed := {
  elements := elements SyntaxToken.raw
  observes := fun _ wire _ observation => wire = [] ∧ observation = observe wire } }

theorem other_wire_not_a_binding : ¬ ImproperCharacterSequenceNeutralization otherWire [7, 27, 8, 9] := by
  rintro ⟨_, _, wire, _, _, changed, observed, _⟩
  have produced : wire = SyntaxToken.raw [7, 27, 8, 9] := changed.1
  have emptyWire : wire = [] := observed.1
  rw [produced] at emptyWire
  cases emptyWire

theorem decoded_control_is_not_executed :
    (run (SyntaxToken.raw [27, 94, 75, 7])).outcome = some ⟨[94, 75, 7], [], false⟩ ∧
      (observe (SyntaxToken.raw [27, 94, 75, 7])).uses = [⟨⟨[27, 94], 0⟩, .escape [94]⟩] := by
  constructor <;> rfl

theorem wrong_effect_not_observed :
    (⟨⟨[27, 8], 1⟩, .escape [9]⟩ : SequenceUse Nat State) ∉
      (observe (SyntaxToken.raw [7, 27, 8, 9])).uses := by decide

theorem empty_sequence_not_valid : ¬ (⟨[], 0⟩ : TokenSpan Nat).Valid 4 := by
  simp [TokenSpan.Valid]

theorem out_of_range_sequence_not_valid : ¬ (⟨[27, 8], 3⟩ : TokenSpan Nat).Valid 4 := by
  simp [TokenSpan.Valid]

end CWE.CharacterSequenceExamples
