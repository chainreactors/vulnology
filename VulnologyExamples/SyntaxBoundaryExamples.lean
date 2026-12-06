import VulnologyExamples.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE147InputTerminators

/-! Executable token protocol with distinct parse-tree boundary nodes. Codes
44, 61, 59, 10 and 124 are parameter, value, record, line/record and expression
delimiters; doubled 10 is a section/record delimiter. Code 0 terminates input.
These are protocol rules, not claims about SMTP, shell, MIME or C strings. -/
namespace CWE.SyntaxBoundaryExamples

inductive Meaning where
  | data (values : List Nat)
  | split (role : BoundaryRole) (left : List Nat) (rest : Meaning)
  | ended (left : List Nat)
  deriving DecidableEq

def prepend (value : Nat) : Meaning → Meaning
  | .data values => .data (value :: values)
  | .split role left rest => .split role (value :: left) rest
  | .ended left => .ended (value :: left)

def addData (value : Nat) (result : BoundaryResult Meaning) : BoundaryResult Meaning :=
  { result with outcome := result.outcome.map (prepend value) }

def addBoundary (role : BoundaryRole) (offset size : Nat)
    (rest : BoundaryResult Meaning) (overlapping : List BoundaryRole := []) : BoundaryResult Meaning where
  outcome := rest.outcome.map (Meaning.split role [])
  boundaries := ⟨role, offset, size⟩ ::
    (overlapping.map fun other => ⟨other, offset, size⟩) ++ rest.boundaries

def parseFrom (offset : Nat) : List (SyntaxToken Nat) → BoundaryResult Meaning
  | [] => ⟨some (.data []), []⟩
  | .literal value :: rest => addData value (parseFrom (offset + 1) rest)
  | .syntax 0 :: _ => ⟨some (.ended []), [⟨.terminator, offset, 1⟩]⟩
  | .syntax 10 :: .syntax 10 :: rest =>
    addBoundary .section offset 2 (parseFrom (offset + 2) rest) [.record]
  | .syntax 10 :: rest => addBoundary .line offset 1 (parseFrom (offset + 1) rest) [.record]
  | .syntax 44 :: rest => addBoundary .parameter offset 1 (parseFrom (offset + 1) rest)
  | .syntax 61 :: rest => addBoundary .value offset 1 (parseFrom (offset + 1) rest)
  | .syntax 59 :: rest => addBoundary .record offset 1 (parseFrom (offset + 1) rest)
  | .syntax 124 :: rest => addBoundary .expression offset 1 (parseFrom (offset + 1) rest)
  | .syntax value :: rest => addData value (parseFrom (offset + 1) rest)

def parse := parseFrom 0

def raw (input : List Nat) : List (SyntaxToken Nat) := SyntaxToken.raw input
def quoted (input : List Nat) : List (SyntaxToken Nat) := SyntaxToken.quoted input

def quoteFirst : List Nat → List (SyntaxToken Nat)
  | [] => []
  | first :: rest => .literal first :: raw rest

def tokens (wire : List (SyntaxToken Nat)) : List Nat := wire.map fun symbol =>
  match symbol with
  | .literal value | .syntax value => value

abbrev elements (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) Meaning where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = (parse wire).outcome
    acceptable := fun input meaning => meaning = .data input }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (parse wire).boundaries ≠ []
  intended := fun input outcome => outcome = some (.data input)

/-- All three encoders preserve token order and count. Origin attribution also
checks the complete source/output slice, so another span cannot be substituted. -/
def model (render : List Nat → List (SyntaxToken Nat)) :
    SyntaxBoundaries (List Nat) (List (SyntaxToken Nat)) Meaning Nat where
  elements := elements render
  source := id
  tokens := tokens
  parse := parse
  requiresNeutralization := fun _ _ _ _ => True
  originates := fun input sourceStart sourceLength wire use =>
    wire = render input ∧ sourceStart = use.start ∧ sourceLength = use.length ∧
      (input.drop sourceStart).take sourceLength = ((tokens wire).drop use.start).take use.length

theorem quoted_parse (input : List Nat) (offset : Nat) :
    parseFrom offset (quoted input) = ⟨some (.data input), []⟩ := by
  induction input generalizing offset with
  | nil => rfl
  | cons value rest ih =>
    change addData value (parseFrom (offset + 1) (quoted rest)) = _
    rw [ih]
    rfl

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  apply changed
  exact congrArg BoundaryResult.outcome (quoted_parse input 0)

theorem quoted_all_roles_safe (input role) : ¬ (model quoted).Failure role input :=
  neutralizedFlow_excludes_syntaxBoundaryFailure (quoted_excludes_special_elements input) role

theorem exposes {render input role} (use : BoundaryUse)
    (present : use ∈ (parse (render input)).boundaries) (classified : use.role = role)
    (outputValid : use.Valid (tokens (render input)).length)
    (sourceValid : use.Valid input.length)
    (sameSlice : (input.drop use.start).take use.length =
      ((tokens (render input)).drop use.start).take use.length)
    (special : (parse (render input)).boundaries ≠ [])
    (changed : (parse (render input)).outcome ≠ some (.data input)) :
    (model render).Failure role input :=
  ⟨trivial, trivial, render input, use, use.start, use.length,
    ⟨rfl, special, rfl, changed⟩, present, classified, outputValid,
      sourceValid.1, sourceValid.2, trivial, rfl, rfl, rfl, sameSlice⟩

theorem parameter_changes : ParameterDelimiterNeutralization (model raw) [7, 44, 8] := by
  apply exposes ⟨.parameter, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem parameter_with_record_changes : ParameterDelimiterNeutralization (model raw) [7, 44, 8, 59, 9] := by
  apply exposes ⟨.parameter, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, addData, addBoundary, prepend]

theorem value_changes : ValueDelimiterNeutralization (model raw) [7, 61, 8] := by
  apply exposes ⟨.value, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem record_changes : RecordDelimiterNeutralization (model raw) [7, 59, 8] := by
  apply exposes ⟨.record, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem line_changes : LineDelimiterNeutralization (model raw) [7, 10, 8] := by
  apply exposes ⟨.line, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem line_also_record : RecordDelimiterNeutralization (model raw) [7, 10, 8] := by
  apply exposes ⟨.record, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem section_changes : SectionDelimiterNeutralization (model raw) [7, 10, 10, 8] := by
  apply exposes ⟨.section, 1, 2⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem section_also_record : RecordDelimiterNeutralization (model raw) [7, 10, 10, 8] := by
  apply exposes ⟨.record, 1, 2⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem expression_changes : ExpressionDelimiterNeutralization (model raw) [7, 124, 8] := by
  apply exposes ⟨.expression, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem terminator_changes : InputTerminatorNeutralization (model raw) [7, 0, 8] := by
  apply exposes ⟨.terminator, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem termination_discards_suffix :
    (parse (raw [7, 0, 8, 44, 9])).outcome = some (.ended [7]) ∧
      (parse (raw [7, 0, 8, 44, 9])).boundaries = [⟨.terminator, 1, 1⟩] := by
  decide

theorem quote_first_insufficient : ParameterDelimiterNeutralization (model quoteFirst) [44, 44, 8] := by
  apply exposes ⟨.parameter, 1, 1⟩ <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem exact_parameter_tree :
    (parse (raw [7, 44, 8])).outcome = some (.split .parameter [7] (.data [8])) := rfl

theorem no_event_excludes_failure {m : SyntaxBoundaries Input Wire Meaning Token} {role input}
    (noEvent : ∀ wire, m.elements.flow.produced input wire →
      ∀ use ∈ (m.parse wire).boundaries, use.role ≠ role) : ¬ m.Failure role input := by
  rintro ⟨_, _, wire, use, _, _, changed, present, classified, _⟩
  exact noEvent wire changed.1 use present classified

theorem role_mem_of_failure {input : List Nat} {role : BoundaryRole}
    (bad : (model raw).Failure role input) :
    role ∈ (parse (raw input)).boundaries.map BoundaryUse.role := by
  rcases bad with ⟨_, _, wire, use, _, _, changed, seen, classified, _⟩
  have actual : wire = raw input := changed.1
  subst wire
  exact List.mem_map.mpr ⟨use, seen, classified⟩

theorem parameter_is_not_value : ¬ ValueDelimiterNeutralization (model raw) [7, 44, 8] := by
  apply no_event_excludes_failure
  intro wire produced use present
  subst wire
  have equal : use = ⟨.parameter, 1, 1⟩ := by simpa [model, parse, raw, SyntaxToken.raw, parseFrom, addData, addBoundary] using present
  subst use
  decide

theorem single_line_is_not_section : ¬ SectionDelimiterNeutralization (model raw) [7, 10, 8] := by
  apply no_event_excludes_failure
  intro wire produced use present
  subst wire
  have choices : use = ⟨.line, 1, 1⟩ ∨ use = ⟨.record, 1, 1⟩ := by
    simpa [model, parse, raw, SyntaxToken.raw, parseFrom, addData, addBoundary] using present
  rcases choices with rfl | rfl <;> simp [BoundaryUse.Valid, tokens, parse, parseFrom, raw, SyntaxToken.raw, quoteFirst, addData, addBoundary, prepend]

theorem post_terminator_is_not_parameter : ¬ ParameterDelimiterNeutralization (model raw) [7, 0, 44, 8] := by
  apply no_event_excludes_failure
  intro wire produced use present
  subst wire
  have equal : use = ⟨.terminator, 1, 1⟩ := by simpa [model, parse, raw, SyntaxToken.raw, parseFrom, addData] using present
  subst use
  decide

theorem termination_is_not_delimiting : ¬ ImproperDelimiterNeutralization (model raw) [7, 0, 8] := by
  rintro ⟨role, delimiter, _, _, wire, use, _, _, changed, present, classified, _⟩
  have produced : wire = raw [7, 0, 8] := changed.1
  subst wire
  have equal : use = ⟨.terminator, 1, 1⟩ := by
    simpa [model, parse, raw, SyntaxToken.raw, parseFrom, addData] using present
  subst use
  cases classified
  exact delimiter

theorem ordinary_input_safe : ¬ ImproperSpecialElementNeutralization (elements raw) [7, 8] := by
  rintro ⟨_, _, wire, _, produced, special, _⟩
  subst wire
  exact special rfl

abbrev missingOrigin := { model raw with originates := fun _ _ _ _ _ => False }

theorem missing_origin_excludes_failure (input role) : ¬ missingOrigin.Failure role input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, origin⟩
  exact origin

theorem zero_length_not_boundary (role start size) :
    ¬ (BoundaryUse.mk role start 0).Valid size := by
  intro h
  exact Nat.not_lt_zero _ h.1

theorem outside_output_not_boundary (role size) :
    ¬ (BoundaryUse.mk role size 1).Valid size := by
  intro h
  exact Nat.not_succ_le_self size h.2

theorem wrong_source_slice : ¬ (model raw).originates [7, 44, 8] 0 1 (raw [7, 44, 8]) ⟨.parameter, 1, 1⟩ := by
  intro h
  exact (by decide : (0 : Nat) ≠ 1) h.2.1

abbrev permitted := { model raw with elements := { elements raw with intended := fun _ _ => True } }

theorem permitted_boundaries_safe (input role) : ¬ permitted.Failure role input := by
  rintro ⟨_, _, _, _, _, _, changed, _⟩
  exact changed.2.2.2 trivial

/-- Real boundary events paired with a different parse result cannot borrow
the actual interpreter's output to establish the change. -/
abbrev wrongResult := { model raw with
  parse := fun wire => { parse wire with outcome := some (.data []) } }

theorem wrong_result_cannot_bind : ¬ ParameterDelimiterNeutralization wrongResult [7, 44, 8] := by
  rintro ⟨_, _, wire, _, _, _, changed, _⟩
  have produced : wire = raw [7, 44, 8] := changed.1
  subst wire
  have interpreted := changed.2.2.1
  change some (Meaning.data []) = some (.split .parameter [7] (.data [8])) at interpreted
  cases interpreted

abbrev parameterAllowed := { model raw with
  elements := { elements raw with
    intended := fun _ outcome => outcome = some (Meaning.split .parameter [7] (.data [8, 59, 9])) }
  requiresNeutralization := fun _ _ _ role => role ≠ .parameter }

/-- An intended parameter boundary cannot borrow an unrelated, unintended
record boundary's interpretation change to claim a parameter weakness. -/
theorem intended_parameter_not_a_failure :
    ¬ ParameterDelimiterNeutralization parameterAllowed [7, 44, 8, 59, 9] := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, required, _⟩
  exact required rfl

theorem unintended_record_still_a_failure :
    RecordDelimiterNeutralization parameterAllowed [7, 44, 8, 59, 9] := by
  refine ⟨trivial, trivial, raw [7, 44, 8, 59, 9], ⟨.record, 3, 1⟩, 3, 1,
    ⟨rfl, ?_, rfl, ?_⟩, ?_, rfl, ?_, by decide, by decide, ?_, rfl, rfl, rfl, rfl⟩
  all_goals simp [parameterAllowed, model, elements, parse, parseFrom, raw, SyntaxToken.raw, tokens,
    addBoundary, addData, prepend, BoundaryUse.Valid]

def wrapped (input : List Nat) : List (SyntaxToken Nat) := .literal 99 :: raw input

def wrappedModel : SyntaxBoundaries (List Nat) (List (SyntaxToken Nat)) Meaning Nat :=
  { model wrapped with
    elements := { elements wrapped with
      intended := fun input outcome => outcome = some (Meaning.data (99 :: input)) }
    originates := fun input sourceStart sourceLength wire use =>
      wire = wrapped input ∧ use.start = sourceStart + 1 ∧ sourceLength = use.length ∧
        (input.drop sourceStart).take sourceLength = ((tokens wire).drop use.start).take use.length }

theorem wrapper_shifts_only_output_span : ParameterDelimiterNeutralization wrappedModel [7, 44, 8] := by
  refine ⟨trivial, trivial, wrapped [7, 44, 8], ⟨.parameter, 2, 1⟩, 1, 1,
    ⟨rfl, ?_, rfl, ?_⟩, ?_, rfl, ?_, by decide, by decide, trivial, rfl, rfl, rfl, rfl⟩
  all_goals simp [wrappedModel, model, elements, wrapped, parse, parseFrom, raw, SyntaxToken.raw, tokens,
    addBoundary, addData, prepend, BoundaryUse.Valid]

end CWE.SyntaxBoundaryExamples
