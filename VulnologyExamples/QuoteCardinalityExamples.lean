import Vulnology.Mod.SpecialElementCardinality
import Vulnology.Mod.QuotingSyntax
import Vulnology.CWE.ObservedProjection

/-! Reuse the approved quotation parser and its actual positions. Cardinality
has no dependency on quotation; this composition connects the existing grammar
to missing/additional general special-element obligations. -/
namespace CWE.QuoteCardinalityExamples

open NeutralizationExamples (Symbol quoted)
open QuotingExamples

variable {Input : Type u} {Wire : Type v} {Result : Type w}

def fromQuotes (m : QuotingSyntax Input Wire Result) : SpecialElementCardinality Input Wire Result where
  observed := m.observed.project QuoteObservation.uses
  rule := m.rule

def model (render : List Nat → List Symbol) (required : Bool := true) := fromQuotes (QuotingExamples.model render required)

theorem missing_quoting_projects {m : QuotingSyntax Input Wire Result} {input}
    (h : m.observed.Failure (fun input observation => (m.rule input).QuoteDefect .missing observation) input) :
    ImproperMissingSpecialElementHandling (fromQuotes m) input :=
  observedSpecialElements_project_failure_iff.mpr h

theorem additional_quoting_projects {m : QuotingSyntax Input Wire Result} {input}
    (h : m.observed.Failure (fun input observation =>
      (m.rule input).QuoteDefect .injected observation ∨ (m.rule input).QuoteDefect .duplicate observation) input) :
    ImproperAdditionalSpecialElementHandling (fromQuotes m) input :=
  observedSpecialElements_project_failure_iff.mpr h

theorem exposesMissing {render : List Nat → List Symbol} {input : List Nat} {required : Bool}
    (defect : (QuotingExamples.rule required).Missing (observe input (render input)).uses)
    (special : (elements render).special input (render input))
    (changed : parse (render input) ≠ some (.quoted [input])) :
    ImproperMissingSpecialElementHandling (model render required) input :=
  ⟨trivial, trivial, render input, parse (render input), (observe input (render input)).uses,
    ⟨rfl, special, rfl, changed⟩, ⟨observe input (render input), ⟨rfl, rfl, rfl⟩, rfl⟩, defect⟩

theorem exposesAdditional {render : List Nat → List Symbol} {input : List Nat} {required : Bool}
    (defect : (QuotingExamples.rule required).Additional (observe input (render input)).uses)
    (special : (elements render).special input (render input))
    (changed : parse (render input) ≠ some (.quoted [input])) :
    ImproperAdditionalSpecialElementHandling (model render required) input :=
  ⟨trivial, trivial, render input, parse (render input), (observe input (render input)).uses,
    ⟨rfl, special, rfl, changed⟩, ⟨observe input (render input), ⟨rfl, rfl, rfl⟩, rfl⟩, defect⟩

theorem missing_quotes : ImproperMissingSpecialElementHandling (model absent) [7, 8] := by
  apply exposesMissing
  · refine ⟨0, by decide, ?_⟩
    change ∀ use ∈ ([] : List SyntaxOccurrence), use.slot ≠ 0
    simp
  · exact Or.inl (by decide)
  · decide

theorem missing_empty_quotes : ImproperMissingSpecialElementHandling (model absent) [] := by
  apply exposesMissing
  · refine ⟨0, by decide, ?_⟩
    change ∀ use ∈ ([] : List SyntaxOccurrence), use.slot ≠ 0
    simp
  · exact Or.inl (by decide)
  · decide

theorem missing_closing_quote : ImproperMissingSpecialElementHandling (model noClosing) [7, 8] := by
  apply exposesMissing
  · refine ⟨1, by decide, ?_⟩
    change ∀ use ∈ ([⟨0, 0⟩] : List SyntaxOccurrence), use.slot ≠ 1
    simp
  · exact Or.inl (by decide)
  · decide

theorem additional_closing_quote : ImproperAdditionalSpecialElementHandling (model duplicateClosing) [7, 8] := by
  apply exposesAdditional
  · exact Or.inr ⟨1, by decide, by decide⟩
  · exact Or.inl (by decide)
  · decide

theorem additional_balanced_quotes : ImproperAdditionalSpecialElementHandling (model unescaped) [7, 0, 0, 8] := by
  apply exposesAdditional
  · exact Or.inl ⟨⟨2, 2⟩, by decide, rfl⟩
  · exact Or.inl (by decide)
  · decide

theorem encoded_all_safe (input required) :
    ¬ ImproperMissingSpecialElementHandling (model encode required) input ∧
      ¬ ImproperAdditionalSpecialElementHandling (model encode required) input :=
  ⟨neutralizedFlow_excludes_observedSpecialElementsFailure (encoded_excludes_special_elements input),
   neutralizedFlow_excludes_observedSpecialElementsFailure (encoded_excludes_special_elements input)⟩

theorem optional_absence_safe : ¬ ImproperMissingSpecialElementHandling (model absent false) [7, 8] := by
  rintro ⟨_, _, _, _, _, _, _, slot, required, _⟩
  cases required

theorem repeated_event_not_additional :
    ¬ (QuotingExamples.rule true).Additional [⟨1, 3⟩, ⟨1, 3⟩] := by
  rintro (⟨use, member, forbidden⟩ | excess)
  · have same : use = ⟨1, 3⟩ := by simpa using member
    subst use
    cases forbidden
  · exact repeated_event_not_duplicate excess

def noOpening (input : List Nat) : List Symbol := quoted input ++ [.separator]

theorem missing_and_additional_coexist :
    ImproperMissingSpecialElementHandling (model noOpening) [7, 8] ∧
      ImproperAdditionalSpecialElementHandling (model noOpening) [7, 8] := by
  constructor
  · apply exposesMissing
    · refine ⟨0, by decide, ?_⟩
      change ∀ use ∈ ([⟨2, 2⟩] : List SyntaxOccurrence), use.slot ≠ 0
      simp
    · exact Or.inl (by decide)
    · decide
  · apply exposesAdditional
    · exact Or.inl ⟨⟨2, 2⟩, by decide, rfl⟩
    · exact Or.inl (by decide)
    · decide

abbrev missingObservation := { model absent with observed := {
  elements := elements absent
  observes := fun _ _ _ _ => False } }

theorem no_observation_safe (input) :
    ¬ ImproperMissingSpecialElementHandling missingObservation input ∧
      ¬ ImproperAdditionalSpecialElementHandling missingObservation input := by
  constructor <;> rintro ⟨_, _, _, _, _, _, observed, _⟩ <;> exact observed

/-- Rejection is the actual handling result of this guarded adapter. The
same source parser still supplies its slots; absence itself is not a failure. -/
def rejecting (render : List Nat → List Symbol) : SpecialElementCardinality (List Nat) (List Symbol) Meaning where
  observed := {
    elements := { elements render with
      flow := { (elements render).flow with interpret := fun _ outcome => outcome = none }
      intended := fun _ outcome => outcome = none }
    observes := fun input wire outcome uses => wire = render input ∧ outcome = none ∧
      uses = (observe input wire).uses }
  rule := fun _ => QuotingExamples.rule true

theorem correct_rejection_safe (input) :
    ¬ ImproperMissingSpecialElementHandling (rejecting absent) input ∧
      ¬ ImproperAdditionalSpecialElementHandling (rejecting duplicateClosing) input := by
  constructor <;> apply neutralizedFlow_excludes_observedSpecialElementsFailure <;>
    rintro ⟨_, _, _, _, _, _, interpreted, changed⟩ <;> exact changed interpreted

theorem additional_without_missing :
    ¬ ImproperMissingSpecialElementHandling (model unescaped) [7, 0, 0, 8] := by
  rintro ⟨_, _, wire, _, _, changed, binding, index, required, missing⟩
  have produced : wire = unescaped [7, 0, 0, 8] := changed.1
  subst wire
  rcases binding with ⟨observation, observed, rfl⟩
  have actual : observation = observe [7, 0, 0, 8] (unescaped [7, 0, 0, 8]) := observed.2.2
  subst observation
  have choices : index = 0 ∨ index = 1 := by simpa [model, fromQuotes, QuotingExamples.model, QuotingExamples.rule] using required
  rcases choices with rfl | rfl
  · exact missing ⟨0, 0⟩ (by decide) rfl
  · exact missing ⟨1, 5⟩ (by decide) rfl

end CWE.QuoteCardinalityExamples
