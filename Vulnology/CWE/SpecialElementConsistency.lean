import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan
import Vulnology.CWE.SyntaxToken

/-! Consistency is a relation among at least two actual special elements or
reserved words. Participants keep their observed order and valid output spans;
the approved grammar determines which complete sets must agree and how. -/
namespace CWE

structure ElementObservation (Token : Type u) where
  uses : List (TokenSpan Token)
  extent : Nat
  deriving DecidableEq

structure SpecialElementConsistency (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type x) where
  observed : ObservedSpecialElements Input Wire Meaning (ElementObservation Token)
  mustAgree : Input → List (TokenSpan Token) → Prop
  consistent : Input → List (TokenSpan Token) → Prop

abbrev SpecialElementConsistency.Defect
    (m : SpecialElementConsistency Input Wire Meaning Token) (input : Input)
    (observation : ElementObservation Token) : Prop :=
  ∃ participants : List (TokenSpan Token),
    (∀ fragment ∈ participants, fragment ∈ observation.uses ∧ fragment.Valid observation.extent) ∧
    participants.Pairwise (fun left right => left.position < right.position) ∧
    2 ≤ participants.length ∧ m.mustAgree input participants ∧ ¬ m.consistent input participants

end CWE
