import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.OccurrenceRule

/-! Quoting obligations are grammar slots, not raw quote counts. Required
slots can be absent, a slot can forbid quotation, and each slot has an approved
capacity. Malformed use comes from the same actual parser assessment. -/
namespace CWE

structure QuoteObservation where
  uses : List SyntaxOccurrence
  wellFormed : Bool
  deriving DecidableEq

inductive QuoteIssue where
  | injected | missing | duplicate | malformed
  deriving DecidableEq

def OccurrenceRule.QuoteDefect (rule : OccurrenceRule) (issue : QuoteIssue) (observation : QuoteObservation) : Prop :=
  match issue with
  | .injected => rule.Forbidden observation.uses
  | .missing => rule.Missing observation.uses
  | .duplicate => rule.Excess observation.uses
  | .malformed => observation.wellFormed = false

structure QuotingSyntax (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  observed : ObservedSpecialElements Input Wire Meaning QuoteObservation
  rule : Input → OccurrenceRule

abbrev QuotingSyntax.Defect (m : QuotingSyntax Input Wire Meaning)
    (input : Input) (observation : QuoteObservation) : Prop :=
  ∃ issue, (m.rule input).QuoteDefect issue observation

end CWE
