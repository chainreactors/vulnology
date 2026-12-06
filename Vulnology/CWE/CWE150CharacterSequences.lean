import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CharacterSequences

/-! CWE-150, Variant. Actual escape, meta or control sequence interpretation,
including malformed-sequence rejection, changes the intended downstream meaning.
The parser's observed effect and actual wire/result must refer to the same use. -/
namespace CWE

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {State : Type y}

abbrev ImproperCharacterSequenceNeutralization
    (m : CharacterSequences Input Wire Meaning Token State) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem characterSequenceNeutralization_implies_improperSpecialElementNeutralization
    {m : CharacterSequences Input Wire Meaning Token State} {input}
    (h : ImproperCharacterSequenceNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
