import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE154VariableDelimiters

/-! A token protocol: %n expands a macro, ~n substitutes argument n, and ${n}
looks up a variable. Tables are separate and host supplied. Unresolved lookups
and malformed active prefixes reject; expansion output remains literal data.
This protocol does not certify a shell, template system or programming language. -/
namespace CWE.ExpansionExamples

structure Environment where
  macros : Nat → Option (List Nat)
  arguments : Nat → Option (List Nat)
  variables : Nat → Option (List Nat)

def environment : Environment where
  macros := fun name => if name = 1 then some [8, 9]
    else if name = 4 then some [36, 123, 3, 125] else none
  arguments := fun index => if index = 2 then some [4, 5] else none
  variables := fun name => if name = 3 then some [6, 7] else none

structure Run where
  outcome : Option (List Nat)
  uses : List (SyntaxUse Nat (ExpansionEffect Nat Nat))

def addData (value : Nat) (rest : Run) : Run :=
  { rest with outcome := rest.outcome.map (value :: ·) }

def expand (fragment : TokenSpan Nat) (effect : ExpansionEffect Nat Nat)
    (value : Option (List Nat)) (resume : Unit → Run) : Run :=
  match value with
  | none => ⟨none, [⟨fragment, effect⟩]⟩
  | some values =>
    let rest := resume ()
    ⟨rest.outcome.map (values ++ ·), ⟨fragment, effect⟩ :: rest.uses⟩

def malformed (offset token : Nat) (role : ExpansionRole) : Run :=
  ⟨none, [⟨⟨[token], offset⟩, .malformed role⟩]⟩

def parseFrom (env : Environment) (offset : Nat) : List (SyntaxToken Nat) → Run
  | [] => ⟨some [], []⟩
  | .literal value :: rest => addData value (parseFrom env (offset + 1) rest)
  | .syntax 37 :: .syntax name :: rest =>
    expand ⟨[37, name], offset⟩ (.macro name (env.macros name)) (env.macros name)
      (fun _ => parseFrom env (offset + 2) rest)
  | .syntax 37 :: _ => malformed offset 37 .macro
  | .syntax 126 :: .syntax index :: rest =>
    expand ⟨[126, index], offset⟩ (.substitution index (env.arguments index)) (env.arguments index)
      (fun _ => parseFrom env (offset + 2) rest)
  | .syntax 126 :: _ => malformed offset 126 .substitution
  | .syntax 36 :: .syntax 123 :: .syntax name :: .syntax 125 :: rest =>
    expand ⟨[36, 123, name, 125], offset⟩ (.variableName name (env.variables name)) (env.variables name)
      (fun _ => parseFrom env (offset + 4) rest)
  | .syntax 36 :: _ => malformed offset 36 .variableName
  | .syntax value :: rest => addData value (parseFrom env (offset + 1) rest)

def parse (env : Environment) := parseFrom env 0

def observe (env : Environment) (wire : List (SyntaxToken Nat)) : SyntaxObservation Nat (ExpansionEffect Nat Nat) :=
  ⟨(parse env wire).uses, wire.length⟩

abbrev elements (env : Environment) (render : List Nat → List (SyntaxToken Nat)) :
    SpecialElementFlow (List Nat) (List (SyntaxToken Nat)) (List Nat) where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = (parse env wire).outcome
    acceptable := fun input meaning => meaning = input }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => (parse env wire).uses ≠ []
  intended := fun input outcome => outcome = some input

def model (env : Environment) (render : List Nat → List (SyntaxToken Nat)) :
    ExpansionSyntax (List Nat) (List (SyntaxToken Nat)) (List Nat) Nat Nat where
  observed := {
    elements := elements env render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = (parse env wire).outcome ∧ observation = observe env wire }
  mustNeutralize := fun _ _ => True

theorem quoted_parse (input : List Nat) (env : Environment) (offset : Nat) :
    parseFrom env offset (SyntaxToken.quoted input) = ⟨some input, []⟩ := by
  induction input generalizing offset with
  | nil => rfl
  | cons value rest ih =>
    change addData value (parseFrom env (offset + 1) (SyntaxToken.quoted rest)) = _
    rw [ih]
    rfl

theorem quoted_excludes_special_elements (env : Environment) (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements env SyntaxToken.quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (congrArg Run.outcome (quoted_parse input env 0))

theorem quoted_all_safe (env : Environment) (input) (role) :
    ¬ ((model env SyntaxToken.quoted).forRole role).Failure input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (quoted_excludes_special_elements env input)

theorem exposes {input role} (use : SyntaxUse Nat (ExpansionEffect Nat Nat))
    (present : use ∈ (observe environment (SyntaxToken.raw input)).uses)
    (valid : use.fragment.Valid (observe environment (SyntaxToken.raw input)).extent)
    (special : (parse environment (SyntaxToken.raw input)).uses ≠ [])
    (changed : (parse environment (SyntaxToken.raw input)).outcome ≠ some input)
    (kind : use.effect.role = role) :
    ((model environment SyntaxToken.raw).forRole role).Failure input :=
  ⟨trivial, trivial, SyntaxToken.raw input, (parse environment (SyntaxToken.raw input)).outcome,
    observe environment (SyntaxToken.raw input), ⟨rfl, special, rfl, changed⟩,
    ⟨rfl, rfl, rfl⟩, use, present, valid, kind, trivial⟩

theorem macro_changes : ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [7, 37, 1, 9] := by
  apply exposes ⟨⟨[37, 1], 1⟩, .macro 1 (some [8, 9])⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem substitution_changes : ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [7, 126, 2, 9] := by
  apply exposes ⟨⟨[126, 2], 1⟩, .substitution 2 (some [4, 5])⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem variable_changes : ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [7, 36, 123, 3, 125, 9] := by
  apply exposes ⟨⟨[36, 123, 3, 125], 1⟩, .variableName 3 (some [6, 7])⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem unresolved_macro_changes : ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37, 99] := by
  apply exposes ⟨⟨[37, 99], 0⟩, .macro 99 none⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem unresolved_substitution_changes : ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [126, 99] := by
  apply exposes ⟨⟨[126, 99], 0⟩, .substitution 99 none⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem unresolved_variable_changes : ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [36, 123, 99, 125] := by
  apply exposes ⟨⟨[36, 123, 99, 125], 0⟩, .variableName 99 none⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem malformed_macro_changes : ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37] := by
  apply exposes ⟨⟨[37], 0⟩, .malformed .macro⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem malformed_substitution_changes : ImproperSubstitutionNeutralization (model environment SyntaxToken.raw) [126] := by
  apply exposes ⟨⟨[126], 0⟩, .malformed .substitution⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem malformed_variable_changes : ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [36, 123, 3] := by
  apply exposes ⟨⟨[36], 0⟩, .malformed .variableName⟩ <;> (try unfold TokenSpan.Valid) <;> decide

theorem expansion_does_not_reexecute_output :
    (parse environment (SyntaxToken.raw [37, 4])).outcome = some [36, 123, 3, 125] ∧
      (observe environment (SyntaxToken.raw [37, 4])).uses = [⟨⟨[37, 4], 0⟩, .macro 4 (some [36, 123, 3, 125])⟩] := by
  constructor <;> rfl

theorem failed_lookup_does_not_execute_suffix :
    (observe environment (SyntaxToken.raw [37, 99, 36, 123, 3, 125])).uses = [⟨⟨[37, 99], 0⟩, .macro 99 none⟩] := rfl

theorem macro_not_variable : ¬ ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [37, 1] := by
  rintro ⟨_, _, wire, _, observation, changed, observed, use, present, _, role, _⟩
  have produced : wire = SyntaxToken.raw [37, 1] := changed.1
  subst wire
  rcases observed with ⟨_, _, rfl⟩
  have equal : use = ⟨⟨[37, 1], 0⟩, .macro 1 (some [8, 9])⟩ := by
    simpa [observe, parse, parseFrom, expand, environment, SyntaxToken.raw] using present
  subst use
  cases role

abbrev permitted := { model environment SyntaxToken.raw with mustNeutralize := fun _ _ => False }

theorem permitted_expansions_safe (input) (role) : ¬ (ExpansionSyntax.forRole permitted role).Failure input := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, required⟩
  exact required

theorem macro_and_variable_coexist :
    ImproperMacroSymbolNeutralization (model environment SyntaxToken.raw) [37, 1, 36, 123, 3, 125] ∧
    ImproperVariableNameDelimiterNeutralization (model environment SyntaxToken.raw) [37, 1, 36, 123, 3, 125] := by
  constructor
  · apply exposes ⟨⟨[37, 1], 0⟩, .macro 1 (some [8, 9])⟩ <;> (try unfold TokenSpan.Valid) <;> decide
  · apply exposes ⟨⟨[36, 123, 3, 125], 2⟩, .variableName 3 (some [6, 7])⟩ <;> (try unfold TokenSpan.Valid) <;> decide

def identityEnvironment := { environment with macros := fun name => some [37, name] }

theorem same_value_not_failure (role) :
    ¬ ((model identityEnvironment SyntaxToken.raw).forRole role).Failure [37, 1] := by
  apply neutralizedFlow_excludes_observedSpecialElementsFailure
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed rfl

abbrev missingObservation := { model environment SyntaxToken.raw with observed := {
  elements := elements environment SyntaxToken.raw
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) (role) :
    ¬ (ExpansionSyntax.forRole missingObservation role).Failure input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

end CWE.ExpansionExamples
