import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan

/-! A group can be well paired yet unintended, or fail because one end is
unmatched. Opening/closing spellings may be equal. Concrete parser observations
bind group ends, actual positions and output extent to this same interpretation. -/
namespace CWE

structure PairedDelimiterRule (Token : Type u) where
  opening : List Token
  closing : List Token
  openingNonempty : opening ≠ []
  closingNonempty : closing ≠ []

structure GroupUse (Token : Type u) where
  opening : Option (TokenSpan Token)
  closing : Option (TokenSpan Token)
  deriving DecidableEq

def GroupUse.Valid (use : GroupUse Token) (extent : Nat) : Prop :=
  (∀ ending, use.opening = some ending → ending.Valid extent) ∧
    (∀ ending, use.closing = some ending → ending.Valid extent)

def GroupUse.Matches (use : GroupUse Token) (rule : PairedDelimiterRule Token) : Prop :=
  (∃ ending, use.opening = some ending ∧ ending.spelling = rule.opening) ∨
    (∃ ending, use.closing = some ending ∧ ending.spelling = rule.closing)

structure GroupObservation (Token : Type u) where
  uses : List (GroupUse Token)
  extent : Nat
  deriving DecidableEq

structure PairedDelimiters (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type z) where
  observed : ObservedSpecialElements Input Wire Meaning (GroupObservation Token)
  rule : Input → GroupUse Token → PairedDelimiterRule Token
  mustNeutralize : Input → GroupUse Token → Prop

abbrev PairedDelimiters.Defect (m : PairedDelimiters Input Wire Meaning Token)
    (input : Input) (observation : GroupObservation Token) : Prop :=
  ∃ use ∈ observation.uses, use.Valid observation.extent ∧
    use.Matches (m.rule input use) ∧ m.mustNeutralize input use

end CWE
