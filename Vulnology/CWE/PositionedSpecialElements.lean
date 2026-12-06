import Vulnology.CWE.NeutralizationExamples

/-! Location is relative to the received source, not the forwarded output.
An approved origin trace binds a real source position to the same downstream
special-element change. Counting positions cannot duplicate one occurrence. -/
namespace CWE

universe u v w z

structure PositionedSpecialElements (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type z) where
  elements : SpecialElementFlow Input Wire Meaning
  source : Input → List Token
  specialToken : Input → Token → Prop
  unneutralized : Input → Nat → Wire → Option Meaning → Prop
  originBinding : ∀ input position wire outcome, unneutralized input position wire outcome →
    ∃ token, (source input)[position]? = some token ∧ specialToken input token
  changeBinding : ∀ input position wire outcome, unneutralized input position wire outcome →
    SpecialElementChange elements input wire outcome

abbrev PositionedSpecialElements.SpecialAt
    (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) (position : Nat) : Prop :=
  ∃ token, (m.source input)[position]? = some token ∧ m.specialToken input token

abbrev PositionedSpecialElements.Leading
    (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) (position : Nat) : Prop :=
  ∀ token ∈ (m.source input).take position, m.specialToken input token

abbrev PositionedSpecialElements.Trailing
    (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) (position : Nat) : Prop :=
  ∀ token ∈ (m.source input).drop (position + 1), m.specialToken input token

abbrev PositionedSpecialElements.Internal
    (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) (position : Nat) : Prop :=
  (∃ token ∈ (m.source input).take position, ¬ m.specialToken input token) ∧
    (∃ token ∈ (m.source input).drop (position + 1), ¬ m.specialToken input token)

abbrev PositionedSpecialElements.Failure
    (m : PositionedSpecialElements Input Wire Meaning Token) (location : Input → Nat → Prop)
    (minimum : Nat) (input : Input) : Prop :=
  m.elements.flow.inScope input ∧ m.elements.received input ∧
    ∃ (positions : List Nat) (wire : Wire) (outcome : Option Meaning),
    positions.Nodup ∧ minimum ≤ positions.length ∧
      (∀ position ∈ positions, m.SpecialAt input position ∧ location input position) ∧
        ∃ position ∈ positions, m.unneutralized input position wire outcome

theorem positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Token} {location : Input → Nat → Prop}
    {minimum : Nat} {input : Input} (h : m.Failure location minimum input) :
    ImproperSpecialElementNeutralization m.elements input := by
  rcases h with ⟨scope, received, _, wire, outcome, _, _, _, position, _, trace⟩
  exact ⟨scope, received, wire, outcome, m.changeBinding _ _ _ _ trace⟩

theorem positionedSpecialElementsFailure_weaken_minimum
    {m : PositionedSpecialElements Input Wire Meaning Token} {location : Input → Nat → Prop}
    {first second : Nat} {input : Input} (bound : first ≤ second)
    (h : m.Failure location second input) : m.Failure location first input := by
  rcases h with ⟨scope, received, positions, wire, outcome, distinct, count, rest⟩
  exact ⟨scope, received, positions, wire, outcome, distinct, Nat.le_trans bound count, rest⟩

theorem neutralizedFlow_excludes_positionedSpecialElementsFailure
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (safe : ¬ ImproperSpecialElementNeutralization m.elements input)
    (location : Input → Nat → Prop) (minimum : Nat) : ¬ m.Failure location minimum input :=
  fun h => safe (positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization h)

theorem PositionedSpecialElements.no_trace {syntaxFlow : PositionedSpecialElements Q String R Char}
    {request location minimum}
    (noTrace : ∀ position wire outcome, ¬ syntaxFlow.unneutralized request position wire outcome) :
    ¬ syntaxFlow.Failure location minimum request := by
  rintro ⟨_,_,_,wire,outcome,_,_,_,position,_,trace⟩
  exact noTrace position wire outcome trace

end CWE
