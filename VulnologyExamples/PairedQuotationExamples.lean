import Vulnology.Mod.PairedDelimiters
import Vulnology.Mod.QuotingSyntax

/-! Compose the paired-group contract with the existing quotation parser.
Adjacent actual quote events form begin/end pairs; an odd final event is an
unmatched opening. The same physical control marker spells both ends. -/
namespace CWE.PairedQuotationExamples

open NeutralizationExamples

def ending (position : Nat) : TokenSpan Nat := ⟨[0], position⟩

def pairs : List SyntaxOccurrence → List (GroupUse Nat)
  | [] => []
  | [first] => [⟨some (ending first.position), none⟩]
  | first :: second :: rest =>
    ⟨some (ending first.position), some (ending second.position)⟩ :: pairs rest

def observe (input : List Nat) (wire : List Symbol) : GroupObservation Nat :=
  ⟨pairs (QuotingExamples.observe input wire).uses, wire.length⟩

abbrev rule : PairedDelimiterRule Nat where
  opening := [0]
  closing := [0]
  openingNonempty := by decide
  closingNonempty := by decide

def model (render : List Nat → List Symbol) :
    PairedDelimiters (List Nat) (List Symbol) QuotingExamples.Meaning Nat where
  observed := {
    elements := QuotingExamples.elements render
    observes := fun input wire outcome observation => wire = render input ∧
      outcome = QuotingExamples.parse wire ∧ observation = observe input wire }
  rule := fun _ _ => rule
  mustNeutralize := fun input use => ¬ (use.opening = some (ending 0) ∧
    use.closing = some (ending (input.length + 1)))

theorem equal_markers_group_changes :
    PairedDelimiterNeutralization (model QuotingExamples.unescaped) [7, 0, 0, 8] := by
  refine ⟨trivial, trivial, QuotingExamples.unescaped [7, 0, 0, 8], some (.quoted [[7], [8]]),
    observe [7, 0, 0, 8] (QuotingExamples.unescaped [7, 0, 0, 8]), ?_, ⟨rfl, rfl, rfl⟩,
    ⟨some (ending 0), some (ending 2)⟩, by decide, ?_, Or.inl ⟨ending 0, rfl, rfl⟩, ?_⟩
  · change SpecialElementChange (QuotingExamples.elements QuotingExamples.unescaped)
      [7, 0, 0, 8] (QuotingExamples.unescaped [7, 0, 0, 8]) (some (.quoted [[7], [8]]))
    exact ⟨rfl, Or.inl (by decide), rfl, by decide⟩
  · constructor <;> intro finish equal <;> cases equal <;> exact ⟨by decide, by decide⟩
  · change ¬ (some (ending 0) = some (ending 0) ∧ some (ending 2) = some (ending 5))
    decide

theorem quote_encoding_all_safe (input) : ¬ PairedDelimiterNeutralization (model QuotingExamples.encode) input :=
  neutralizedFlow_excludes_observedSpecialElementsFailure (QuotingExamples.encoded_excludes_special_elements input)

theorem opening_can_equal_closing : rule.opening = rule.closing := rfl

end CWE.PairedQuotationExamples
