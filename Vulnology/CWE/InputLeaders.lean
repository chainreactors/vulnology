import Vulnology.CWE.ObservedSpecialElements

/-! Input leaders are grammar-defined sequences. Their absence, malformed
spelling and disallowed repetition are different structural failures. -/
namespace CWE

structure LeaderRule (Token : Type u) where
  marker : List Token
  nonempty : marker ≠ []
  required : Bool
  single : Bool

structure LeaderObservation (Token : Type u) where
  leaders : List (List Token)
  deriving DecidableEq

inductive LeaderIssue where
  | missing | malformed | multiple
  deriving DecidableEq

def LeaderRule.Defect (rule : LeaderRule Token) (issue : LeaderIssue)
    (observation : LeaderObservation Token) : Prop :=
  match issue with
  | .missing => rule.required = true ∧ observation.leaders = []
  | .malformed => ∃ fragment ∈ observation.leaders, fragment ≠ rule.marker
  | .multiple => rule.single = true ∧ 1 < observation.leaders.length

structure InputLeaders (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type z) where
  observed : ObservedSpecialElements Input Wire Meaning (LeaderObservation Token)
  rule : Input → LeaderRule Token

abbrev InputLeaders.Defect
    (m : InputLeaders Input Wire Meaning Token) (input : Input) (observation : LeaderObservation Token) : Prop :=
  ∃ issue, (m.rule input).Defect issue observation

end CWE
