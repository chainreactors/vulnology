import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken

/-! Parser-reported syntax boundaries with source provenance. Roles may overlap:
one parsed span can be both a line and a record boundary. A boundary can contain
several tokens. The host approves the parser, its role semantics and the origin
relation; neither a role label nor an occurrence in the input proves a failure. -/
namespace CWE

inductive BoundaryRole where
  | parameter | value | record | line | section | expression | terminator
  deriving DecidableEq, BEq

def BoundaryRole.IsDelimiter : BoundaryRole → Prop
  | .terminator => False
  | _ => True

structure BoundaryUse where
  role : BoundaryRole
  start : Nat
  length : Nat
  deriving DecidableEq, BEq

def BoundaryUse.Valid (use : BoundaryUse) (size : Nat) : Prop :=
  0 < use.length ∧ use.start + use.length ≤ size

structure BoundaryResult (Meaning : Type u) where
  outcome : Option Meaning
  boundaries : List BoundaryUse

structure SyntaxBoundaries (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type z) where
  elements : SpecialElementFlow Input Wire Meaning
  source : Input → List Token
  tokens : Wire → List Token
  parse : Wire → BoundaryResult Meaning
  requiresNeutralization : Input → Nat → Nat → BoundaryRole → Prop
  originates : Input → Nat → Nat → Wire → BoundaryUse → Prop

/-- The produced wire is actually interpreted as the parser's result, with an
unintended meaning and a special-element witness. The parser's boundary event
must trace to a nonempty, valid span of this same received input and output.
The selected source span must require neutralization for this role. Output
offsets need not equal original offsets; encoders can change lengths. -/
abbrev SyntaxBoundaries.Failure
    (m : SyntaxBoundaries Input Wire Meaning Token) (role : BoundaryRole) (input : Input) : Prop :=
  m.elements.flow.inScope input ∧ m.elements.received input ∧
    ∃ wire use sourceStart sourceLength,
      SpecialElementChange m.elements input wire (m.parse wire).outcome ∧
        use ∈ (m.parse wire).boundaries ∧ use.role = role ∧
          use.Valid (m.tokens wire).length ∧
            0 < sourceLength ∧ sourceStart + sourceLength ≤ (m.source input).length ∧
              m.requiresNeutralization input sourceStart sourceLength role ∧
                m.originates input sourceStart sourceLength wire use

theorem syntaxBoundaryFailure_implies_improperSpecialElementNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {role input}
    (h : m.Failure role input) : ImproperSpecialElementNeutralization m.elements input := by
  rcases h with ⟨scope, received, wire, _, _, _, changed, _⟩
  exact ⟨scope, received, wire, (m.parse wire).outcome, changed⟩

theorem neutralizedFlow_excludes_syntaxBoundaryFailure
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (safe : ¬ ImproperSpecialElementNeutralization m.elements input) (role) :
    ¬ m.Failure role input :=
  fun h => safe (syntaxBoundaryFailure_implies_improperSpecialElementNeutralization h)

end CWE
