import Vulnology.CWE.NeutralizationModel

/-! A small executable token grammar, not a SQL, shell or programming-language
parser. It tests the generic semantic obligations and sink specializations.
Real-language interpretations and context classification require host bindings. -/
namespace CWE.NeutralizationExamples

inductive Symbol where
  | literal (value : Nat)
  | separator
  deriving DecidableEq

def parse : List Symbol → List (List Nat)
  | [] => [[]]
  | .separator :: rest => [] :: parse rest
  | .literal value :: rest =>
    match parse rest with
    | [] => [[value]]
    | first :: following => (value :: first) :: following

def raw (input : List Nat) : List Symbol :=
  input.map fun value => if value = 0 then .separator else .literal value

def quoted (input : List Nat) : List Symbol := input.map Symbol.literal

theorem quoted_preserves_interpretation (input : List Nat) : parse (quoted input) = [input] := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    change (match parse (quoted rest) with
      | [] => [[value]]
      | first :: following => (value :: first) :: following) = [value :: rest]
    rw [ih]

abbrev flow (render : List Nat → List Symbol) : MessageFlow (List Nat) (List Symbol) (List (List Nat)) where
  inScope := fun _ => True
  produced := fun input wire => wire = render input
  interpret := fun wire outcome => outcome = some (parse wire)
  acceptable := fun input meaning => meaning = [input]

abbrev elements (render : List Nat → List Symbol) : SpecialElementFlow (List Nat) (List Symbol) (List (List Nat)) where
  flow := flow render
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun _ wire => Symbol.separator ∈ wire
  intended := fun input outcome => outcome = some [input]

abbrev encoding (render : List Nat → List Symbol) : OutputEncoding (List Nat) (List Symbol) (List (List Nat)) Nat where
  flow := flow render
  structureOf := Option.map List.length
  intendedStructure := fun _ => 1

abbrev command (language : CommandLanguage) : CommandFlow (List Nat) (List Symbol) (List (List Nat)) where
  elements := elements raw
  language := fun _ => language
  interpretCommand := fun _ wire outcome => outcome = some (parse wire)

abbrev query (language : QueryLanguage) : QueryFlow (List Nat) (List Symbol) (List (List Nat)) where
  elements := elements raw
  accessesDataStore := fun input wire => wire = raw input
  language := fun _ => language
  interpretQuery := fun _ wire outcome => outcome = some (parse wire)

abbrev code (use : CodeUse) : CodeFlow (List Nat) (List Symbol) (List (List Nat)) where
  elements := elements raw
  use := fun _ => use
  reaches := fun input wire mode => wire = raw input ∧ mode = use

theorem unquoted_separator_changes_interpretation :
    ImproperSpecialElementNeutralization (elements raw) [7, 0, 8] := by
  refine ⟨trivial, trivial, raw [7, 0, 8], some [[7], [8]], rfl, by decide, rfl, ?_⟩
  decide

theorem constructed_output_injection : DownstreamInjection (elements raw) [7, 0, 8] :=
  ⟨unquoted_separator_changes_interpretation, trivial, trivial⟩

theorem interpreted_sink_context
    {context : List Nat → List Symbol → Option (List (List Nat)) → Prop}
    (bound : context [7, 0, 8] (raw [7, 0, 8]) (some [[7], [8]])) :
    InjectionInContext (elements raw) context [7, 0, 8] :=
  ⟨trivial, trivial, trivial, trivial, raw [7, 0, 8], some [[7], [8]],
    ⟨rfl, by decide, rfl, by decide⟩, bound⟩

theorem command_injection (language : CommandLanguage) :
    CommandInjection (command language) [7, 0, 8] := interpreted_sink_context rfl

theorem query_injection (language : QueryLanguage) :
    QueryInjection (query language) [7, 0, 8] := interpreted_sink_context ⟨rfl, rfl⟩

theorem code_injection (use : CodeUse) :
    CodeInjection (code use) [7, 0, 8] := interpreted_sink_context ⟨rfl, rfl⟩

theorem unquoted_output_violates_boundary : ImproperNeutralization (flow raw) [7, 0, 8] :=
  downstreamInjection_with_safety_binding_implies_improperNeutralization
    constructed_output_injection (by
      intro outcome safe
      cases outcome with
      | none => exact False.elim safe
      | some meaning => exact congrArg some safe)

theorem output_structure_changed : ImproperOutputEncoding (encoding raw) [7, 0, 8] :=
  ⟨trivial, raw [7, 0, 8], some [[7], [8]], rfl, rfl, by decide⟩

theorem quoted_all_results_safe : ∀ input wire outcome,
    (flow quoted).inScope input → (flow quoted).produced input wire →
      (flow quoted).interpret wire outcome → (flow quoted).SafeResult input outcome := by
  intro input wire outcome _ produced interpreted
  subst wire
  subst outcome
  exact quoted_preserves_interpretation input

theorem quoted_excludes_neutralization (input : List Nat) :
    ¬ ImproperNeutralization (flow quoted) input :=
  safeBoundary_excludes_improperNeutralization quoted_all_results_safe input

theorem quoted_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements quoted) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (congrArg some (quoted_preserves_interpretation input))

theorem quoted_excludes_injection (input : List Nat) : ¬ DownstreamInjection (elements quoted) input :=
  fun h => quoted_excludes_special_elements input h.1

theorem quoted_excludes_encoding_failure (input : List Nat) :
    ¬ ImproperOutputEncoding (encoding quoted) input := by
  rintro ⟨_, wire, outcome, produced, interpreted, changed⟩
  subst wire
  subst outcome
  apply changed
  change some (List.length (parse (quoted input))) = some 1
  rw [quoted_preserves_interpretation]
  rfl

theorem custom_command_is_not_os_injection :
    CommandInjection (command (.other "custom protocol")) [7, 0, 8] ∧
      ¬ OSCommandInjection (command (.other "custom protocol")) [7, 0, 8] :=
  ⟨command_injection _, fun h => CommandLanguage.noConfusion h.2⟩

theorem os_command_context : OSCommandInjection (command .operatingSystem) [7, 0, 8] :=
  ⟨command_injection _, rfl⟩

theorem non_sql_query_is_not_sql_injection :
    QueryInjection (query (.other "LDAP")) [7, 0, 8] ∧
      ¬ SQLInjection (query (.other "LDAP")) [7, 0, 8] :=
  ⟨query_injection _, fun h => QueryLanguage.noConfusion h.2⟩

theorem sql_query_context : SQLInjection (query .sql) [7, 0, 8] :=
  ⟨query_injection _, rfl⟩

theorem code_generation_context : CodeInjection (code .generated) [7, 0, 8] :=
  code_injection _

theorem dynamic_code_context : DynamicCodeInjection (code .dynamicEvaluation) [7, 0, 8] :=
  ⟨code_injection _, rfl⟩

theorem saved_code_context : SavedCodeInjection (code .savedExecutable) [7, 0, 8] :=
  ⟨code_injection _, rfl⟩

theorem generated_is_not_dynamic : ¬ DynamicCodeInjection (code .generated) [7, 0, 8] :=
  fun h => CodeUse.noConfusion h.2

theorem dynamic_is_not_saved : ¬ SavedCodeInjection (code .dynamicEvaluation) [7, 0, 8] :=
  fun h => CodeUse.noConfusion h.2

/-- A sink label cannot substitute for evidence about the actual output. -/
abbrev commandLabelOnly :=
  { command .operatingSystem with interpretCommand := fun _ _ _ => False }

abbrev queryLabelOnly :=
  { query .sql with accessesDataStore := fun _ _ => False }

abbrev codeLabelOnly :=
  { code .dynamicEvaluation with reaches := fun _ _ _ => False }

theorem command_label_without_sink :
    DownstreamInjection commandLabelOnly.elements [7, 0, 8] ∧
      ¬ OSCommandInjection commandLabelOnly [7, 0, 8] := by
  refine ⟨constructed_output_injection, ?_⟩
  rintro ⟨h, _⟩
  rcases h.2.2.2.2 with ⟨_, _, _, impossible⟩
  exact impossible

theorem query_label_without_sink :
    DownstreamInjection queryLabelOnly.elements [7, 0, 8] ∧
      ¬ SQLInjection queryLabelOnly [7, 0, 8] := by
  refine ⟨constructed_output_injection, ?_⟩
  rintro ⟨h, _⟩
  rcases h.2.2.2.2 with ⟨_, _, _, impossible, _⟩
  exact impossible

theorem code_label_without_sink :
    DownstreamInjection codeLabelOnly.elements [7, 0, 8] ∧
      ¬ DynamicCodeInjection codeLabelOnly [7, 0, 8] := by
  refine ⟨constructed_output_injection, ?_⟩
  rintro ⟨h, _⟩
  rcases h.2.2.2.2 with ⟨_, _, _, impossible⟩
  exact impossible

/-- A real sink on a different wire still does not bind the changed output. -/
abbrev queryOnOtherWire :=
  { query .sql with accessesDataStore := fun _ wire => wire = [] }

theorem unrelated_query_is_not_a_binding : ¬ SQLInjection queryOnOtherWire [7, 0, 8] := by
  rintro ⟨h, _⟩
  rcases h.2.2.2.2 with ⟨wire, _, changed, used, _⟩
  have produced : wire = raw [7, 0, 8] := changed.1
  have usedEmpty : wire = [] := used
  rw [produced] at usedEmpty
  cases usedEmpty

/-- Losing well-formedness suffices for the pillar; special-element injection
still requires its separate control/syntax and influence witnesses. -/
abbrev malformed : MessageFlow Unit Unit Unit where
  inScope := fun _ => True
  produced := fun _ _ => True
  interpret := fun _ result => result = none
  acceptable := fun _ _ => True

theorem malformed_boundary : ImproperNeutralization malformed () :=
  ⟨trivial, (), none, trivial, rfl, fun safe => safe⟩

/-- A structure projection can intentionally ignore an interpretation change.
Neither CWE-116 nor CWE-74 is automatically the other one's definition. -/
abbrev sameStructure : OutputEncoding (List Nat) (List Symbol) (List (List Nat)) Nat :=
  { encoding raw with structureOf := fun _ => some 1 }

theorem injection_without_structure_failure :
    DownstreamInjection (elements raw) [7, 0, 8] ∧
      ¬ ImproperOutputEncoding sameStructure [7, 0, 8] := by
  refine ⟨constructed_output_injection, ?_⟩
  rintro ⟨_, _, _, _, _, changed⟩
  exact changed rfl

theorem controlled_commands_allowed_by_policy :
    ¬ DownstreamInjection { elements raw with intended := fun _ _ => True } [7, 0, 8] := by
  rintro ⟨⟨_, _, _, _, _, _, _, changed⟩, _, _⟩
  exact changed trivial

abbrev contentFlow :=
  { flow raw with acceptable := fun input groups => groups.flatten = input.filter (· != 0) }

abbrev contentElements := { elements raw with flow := contentFlow }
abbrev contentEncoding := { encoding raw with flow := contentFlow }

theorem regrouping_preserves_content : ¬ ImproperNeutralization contentFlow [7, 0, 8] := by
  rintro ⟨_, wire, outcome, produced, interpreted, violation⟩
  subst wire
  subst outcome
  exact violation rfl

theorem injection_preserving_content :
    DownstreamInjection contentElements [7, 0, 8] ∧ ¬ ImproperNeutralization contentFlow [7, 0, 8] :=
  ⟨constructed_output_injection, regrouping_preserves_content⟩

theorem structure_change_preserving_content :
    ImproperOutputEncoding contentEncoding [7, 0, 8] ∧ ¬ ImproperNeutralization contentFlow [7, 0, 8] :=
  ⟨output_structure_changed, regrouping_preserves_content⟩

end CWE.NeutralizationExamples
