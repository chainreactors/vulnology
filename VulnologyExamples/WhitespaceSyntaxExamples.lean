import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE156Whitespace

/-! A field protocol recognizes active space and tab. Repeated separators retain
empty fields. Other code units, including newline, remain ordinary data here;
real whitespace sets and interpretation rules belong to the approved grammar. -/
namespace CWE.WhitespaceExamples

structure State where
  fields : List (List Nat)
  current : List Nat
  deriving DecidableEq

def initial : State := ⟨[], []⟩

def push (state : State) (value : Nat) : State := { state with current := state.current ++ [value] }
def separate (state : State) : State := ⟨state.fields ++ [state.current], []⟩
def isWhitespace (value : Nat) : Bool := value == 32 || value == 9

structure Run where
  state : State
  uses : List (SyntaxUse Nat (WhitespaceEffect State))

def record (position value : Nat) (before after : State) (rest : Run) : Run :=
  { rest with uses := ⟨⟨[value], position⟩, ⟨before, after⟩⟩ :: rest.uses }

def runFrom (offset : Nat) (state : State) : List (SyntaxToken Nat) → Run
  | [] => ⟨state, []⟩
  | .literal value :: rest => runFrom (offset + 1) (push state value) rest
  | .syntax value :: rest =>
    if isWhitespace value then
      record offset value state (separate state) (runFrom (offset + 1) (separate state) rest)
    else runFrom (offset + 1) (push state value) rest

def run := runFrom 0 initial

def observe (wire : List (SyntaxToken Nat)) : SyntaxObservation Nat (WhitespaceEffect State) :=
  ⟨(run wire).uses, wire.length⟩

abbrev elements (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) State where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = some (run wire).state
    acceptable := fun input state => state = ⟨[], input⟩ }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (run wire).uses ≠ []
  intended := fun input outcome => outcome = some ⟨[], input⟩

def model (render : List Nat → List (SyntaxToken Nat)) :
    WhitespaceSyntax (List Nat) (List (SyntaxToken Nat)) State Nat State where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = some (run wire).state ∧ observation = observe wire }
  mustNeutralize := fun _ _ => True

theorem quoted_run (input : List Nat) (state : State) (offset : Nat) :
    runFrom offset state (SyntaxToken.quoted input) = ⟨{ state with current := state.current ++ input }, []⟩ := by
  induction input generalizing state offset with
  | nil => simp [SyntaxToken.quoted, runFrom]
  | cons value rest ih =>
    change runFrom (offset + 1) (push state value) (SyntaxToken.quoted rest) = _
    rw [ih]
    simp [push, List.append_assoc]

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  apply changed
  simpa [run, initial] using congrArg (fun result => some result.state) (quoted_run input initial 0)

theorem quoted_all_safe (input) : ¬ ImproperWhitespaceNeutralization (model SyntaxToken.quoted) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements input)

theorem exposes {input} (use : SyntaxUse Nat (WhitespaceEffect State))
    (present : use ∈ (observe (SyntaxToken.raw input)).uses)
    (valid : use.fragment.Valid (observe (SyntaxToken.raw input)).extent)
    (special : (run (SyntaxToken.raw input)).uses ≠ [])
    (changed : (run (SyntaxToken.raw input)).state ≠ ⟨[], input⟩) :
    ImproperWhitespaceNeutralization (model SyntaxToken.raw) input :=
  ⟨trivial, trivial, SyntaxToken.raw input, some (run (SyntaxToken.raw input)).state,
    observe (SyntaxToken.raw input), ⟨rfl, special, rfl, fun h => changed (Option.some.inj h)⟩,
    ⟨rfl, rfl, rfl⟩, use, present, valid, trivial⟩

theorem space_changes : ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32, 8] := by
  apply exposes ⟨⟨[32], 1⟩, ⟨⟨[], [7]⟩, ⟨[[7]], []⟩⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem tab_changes : ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 9, 8] := by
  apply exposes ⟨⟨[9], 1⟩, ⟨⟨[], [7]⟩, ⟨[[7]], []⟩⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem repeated_whitespace_changes : ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32, 32, 8] := by
  apply exposes ⟨⟨[32], 2⟩, ⟨⟨[[7]], []⟩, ⟨[[7], []], []⟩⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem leading_whitespace_changes : ImproperWhitespaceNeutralization (model SyntaxToken.raw) [32, 7] := by
  apply exposes ⟨⟨[32], 0⟩, ⟨initial, ⟨[[]], []⟩⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem trailing_whitespace_changes : ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32] := by
  apply exposes ⟨⟨[32], 1⟩, ⟨⟨[], [7]⟩, ⟨[[7]], []⟩⟩⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem repeated_retains_empty_field : (run (SyntaxToken.raw [7, 32, 32, 8])).state = ⟨[[7], []], [8]⟩ := rfl

theorem space_and_tab_same_fields :
    (run (SyntaxToken.raw [7, 32, 8])).state = (run (SyntaxToken.raw [7, 9, 8])).state := rfl

theorem newline_not_whitespace_here :
    ¬ ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 10, 8] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, _, produced, special, _⟩
  subst wire
  exact special rfl

theorem wrong_state_not_observed :
    (⟨⟨[32], 1⟩, ⟨initial, initial⟩⟩ : SyntaxUse Nat (WhitespaceEffect State)) ∉
      (observe (SyntaxToken.raw [7, 32, 8])).uses := by decide

abbrev permitted := { model SyntaxToken.raw with mustNeutralize := fun _ _ => False }

theorem permitted_whitespace_not_failure (input) : ¬ ImproperWhitespaceNeutralization permitted input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, required⟩
  exact required

abbrev missingObservation := { model SyntaxToken.raw with observed := {
  elements := elements SyntaxToken.raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperWhitespaceNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

end CWE.WhitespaceExamples
