import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan

/-! A parser-bound syntax occurrence with its actual effect and local obligation.
Effect types belong to each grammar. The shared layer only checks nonempty output
spans and connects the assessment to the same message interpretation. -/
namespace CWE

structure SyntaxUse (Token : Type u) (Effect : Type v) where
  fragment : TokenSpan Token
  effect : Effect
  deriving DecidableEq

structure SyntaxObservation (Token : Type u) (Effect : Type v) where
  uses : List (SyntaxUse Token Effect)
  extent : Nat
  deriving DecidableEq

structure InterpretedSyntax (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Token : Type x) (Effect : Type y) where
  observed : ObservedSpecialElements Input Wire Meaning (SyntaxObservation Token Effect)
  mustNeutralize : Input → SyntaxUse Token Effect → Prop

abbrev InterpretedSyntax.Defect (m : InterpretedSyntax Input Wire Meaning Token Effect)
    (input : Input) (observation : SyntaxObservation Token Effect) : Prop :=
  ∃ use ∈ observation.uses, use.fragment.Valid observation.extent ∧ m.mustNeutralize input use

abbrev InterpretedSyntax.Failure (m : InterpretedSyntax Input Wire Meaning Token Effect)
    (input : Input) : Prop := m.observed.Failure m.Defect input

theorem interpretedSyntaxFailure_implies_improperSpecialElementNeutralization
    {m : InterpretedSyntax Input Wire Meaning Token Effect} {input}
    (h : m.Failure input) : ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
