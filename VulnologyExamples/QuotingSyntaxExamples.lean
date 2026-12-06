import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule
import Vulnology.CWE.CWE149QuotingSyntax
import VulnologyExamples.NeutralizationExamples

/-! Reuse the existing literal/control token type and raw/quoted encoders.
Here its control marker toggles quotation, with equal opening/closing markers.
Literal-only messages are bare data; quoted messages can contain several frames;
literal data outside a frame in a mixed message or unmatched quotes fail parsing.
These are explicit token grammar rules, not an external language parser. -/
namespace CWE.QuotingExamples

open NeutralizationExamples

inductive Meaning where
  | bare (data : List Nat)
  | quoted (frames : List (List Nat))
  deriving DecidableEq

def prepend (value : Nat) : List (List Nat) → List (List Nat)
  | [] => [[value]]
  | first :: following => (value :: first) :: following

def scan (inside : Bool) : List Symbol → Option (List (List Nat))
  | [] => if inside then none else some []
  | .literal value :: rest => if inside then (scan true rest).map (prepend value) else none
  | .separator :: rest => if inside then (scan false rest).map ([] :: ·) else scan true rest

def parse (wire : List Symbol) : Option Meaning :=
  if wire.all (fun symbol => match symbol with | .literal _ => true | .separator => false) then
    some (.bare (wire.filterMap fun symbol => match symbol with | .literal value => some value | .separator => none))
  else (scan false wire).map Meaning.quoted

def encode (input : List Nat) : List Symbol := .separator :: quoted input ++ [.separator]
def unescaped (input : List Nat) : List Symbol := .separator :: raw input ++ [.separator]
def absent (input : List Nat) : List Symbol := quoted input
def noClosing (input : List Nat) : List Symbol := .separator :: quoted input
def duplicateClosing (input : List Nat) : List Symbol := encode input ++ [.separator]

def slot (input : List Nat) (position : Nat) : Nat :=
  if position = 0 then 0 else if input.length + 1 ≤ position then 1 else 2

def observe (input : List Nat) (wire : List Symbol) : QuoteObservation where
  uses := wire.zipIdx.filterMap fun (symbol, position) => match symbol with
    | .literal _ => none
    | .separator => some ⟨slot input position, position⟩
  wellFormed := (parse wire).isSome

def rule (required : Bool) : OccurrenceRule where
  requiredSlots := if required then [0, 1] else []
  capacity := fun index => if index = 2 then 0 else 1
  requiredAllowed := by
    cases required with
    | false => simp
    | true =>
      intro index member
      have choices : index = 0 ∨ index = 1 := by simpa using member
      rcases choices with rfl | rfl <;> decide

abbrev elements (render : List Nat → List Symbol) : SpecialElementFlow (List Nat) (List Symbol) Meaning where
  flow := {
    inScope := fun _ => True
    produced := fun input wire => wire = render input
    interpret := fun wire outcome => outcome = parse wire
    acceptable := fun input meaning => meaning = .quoted [input] }
  received := fun _ => True
  externallyInfluenced := fun _ => True
  constructed := fun _ => True
  special := fun input wire => (observe input wire).uses ≠ [⟨0, 0⟩, ⟨1, input.length + 1⟩] ∨
    (observe input wire).wellFormed = false
  intended := fun input outcome => outcome = some (.quoted [input])

def model (render : List Nat → List Symbol) (required : Bool := true) :
    QuotingSyntax (List Nat) (List Symbol) Meaning where
  observed := {
    elements := elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = parse wire ∧ observation = observe input wire }
  rule := fun _ => rule required

theorem scan_quoted_body (input : List Nat) : scan true (quoted input ++ [.separator]) = some [input] := by
  induction input with
  | nil => rfl
  | cons value rest ih =>
    change (scan true (quoted rest ++ [.separator])).map (prepend value) = some [value :: rest]
    rw [ih]
    rfl

theorem encoded_preserves_data (input : List Nat) : parse (encode input) = some (.quoted [input]) := by
  change (scan true (quoted input ++ [.separator])).map Meaning.quoted = some (.quoted [input])
  rw [scan_quoted_body]
  rfl

theorem encoded_excludes_special_elements (input : List Nat) :
    ¬ ImproperSpecialElementNeutralization (elements encode) input := by
  rintro ⟨_, _, wire, outcome, produced, _, interpreted, changed⟩
  subst wire
  subst outcome
  exact changed (encoded_preserves_data input)

theorem encoded_all_rules_safe (input required) :
    ¬ ImproperQuotingSyntaxNeutralization (model encode required) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (encoded_excludes_special_elements input)

theorem exposes {render input required} (issue : QuoteIssue)
    (defect : (rule required).QuoteDefect issue (observe input (render input)))
    (special : (elements render).special input (render input))
    (changed : parse (render input) ≠ some (.quoted [input])) :
    ImproperQuotingSyntaxNeutralization (model render required) input :=
  ⟨trivial, trivial, render input, parse (render input), observe input (render input),
    ⟨rfl, special, rfl, changed⟩, ⟨rfl, rfl, rfl⟩, issue, defect⟩

theorem injected_quote : ImproperQuotingSyntaxNeutralization (model unescaped) [7, 0, 8] := by
  apply exposes .injected
  · refine ⟨⟨2, 2⟩, ?_, rfl⟩
    change SyntaxOccurrence.mk 2 2 ∈ [⟨0, 0⟩, ⟨2, 2⟩, ⟨1, 4⟩]
    decide
  · exact Or.inl (by decide)
  · decide

theorem absent_quotes : ImproperQuotingSyntaxNeutralization (model absent) [7, 8] := by
  apply exposes .missing
  · refine ⟨0, by decide, ?_⟩
    change ∀ use ∈ ([] : List SyntaxOccurrence), use.slot ≠ 0
    simp
  · exact Or.inl (by decide)
  · decide

theorem empty_missing_quotes : ImproperQuotingSyntaxNeutralization (model absent) [] := by
  apply exposes .missing
  · refine ⟨0, by decide, ?_⟩
    change ∀ use ∈ ([] : List SyntaxOccurrence), use.slot ≠ 0
    simp
  · exact Or.inl (by decide)
  · decide

theorem duplicate_closing : ImproperQuotingSyntaxNeutralization (model duplicateClosing) [7, 8] := by
  apply exposes .duplicate
  · exact ⟨1, by decide, by decide⟩
  · exact Or.inl (by decide)
  · decide

theorem malformed_quoting : ImproperQuotingSyntaxNeutralization (model noClosing) [7, 8] := by
  apply exposes .malformed
  · rfl
  · exact Or.inr rfl
  · decide

theorem balanced_injection : ImproperQuotingSyntaxNeutralization (model unescaped) [7, 0, 0, 8] := by
  apply exposes .injected
  · refine ⟨⟨2, 2⟩, ?_, rfl⟩
    change SyntaxOccurrence.mk 2 2 ∈ [⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨1, 5⟩]
    decide
  · exact Or.inl (by decide)
  · decide

theorem balanced_injection_tree : parse (unescaped [7, 0, 0, 8]) = some (.quoted [[7], [8]]) := rfl

theorem literal_quote_data_preserved : parse (encode [7, 0, 8]) = some (.quoted [[7, 0, 8]]) :=
  encoded_preserves_data _

theorem optional_absence_not_a_defect : ¬ ImproperQuotingSyntaxNeutralization (model absent false) [7, 8] := by
  rintro ⟨_, _, wire, _, observation, changed, binding, issue, defect⟩
  have produced : wire = absent [7, 8] := changed.1
  have observed : observation = observe [7, 8] wire := binding.2.2
  subst wire
  subst observation
  cases issue <;> simp [model, rule, OccurrenceRule.QuoteDefect, OccurrenceRule.Forbidden, OccurrenceRule.Missing, OccurrenceRule.Excess, List.eraseDups, List.eraseDups.loop, observe, slot, parse, absent, quoted] at defect

theorem repeated_event_not_duplicate : ¬ (rule true).QuoteDefect .duplicate
    ⟨[⟨1, 3⟩, ⟨1, 3⟩], true⟩ := by
  rintro ⟨index, positive, excess⟩
  by_cases same : index = 1
  · subst index
    simp [rule, List.eraseDups, List.eraseDups.loop] at excess
  · have different : (1 : Nat) ≠ index := Ne.symm same
    have noInstances : ([⟨1, 3⟩, ⟨1, 3⟩] : List SyntaxOccurrence).filter (fun use => use.slot == index) = [] := by
      simp [different]
    change (rule true).capacity index <
      ((([⟨1, 3⟩, ⟨1, 3⟩] : List SyntaxOccurrence).filter (fun use => use.slot == index)).map SyntaxOccurrence.position).eraseDups.length at excess
    rw [noInstances] at excess
    exact Nat.not_lt_zero _ excess

abbrev missingObservation := { model unescaped with observed := {
  elements := elements unescaped
  observes := fun _ _ _ _ => False } }

theorem missing_observation_safe (input) : ¬ ImproperQuotingSyntaxNeutralization missingObservation input := by
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact observed

theorem duplicate_evidence_does_not_hide_extra : (rule true).QuoteDefect .duplicate
    ⟨[⟨1, 3⟩, ⟨1, 3⟩, ⟨1, 4⟩], true⟩ :=
  ⟨1, by decide, by decide⟩

end CWE.QuotingExamples
