import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.WhitespaceSyntax

/-! CWE-156, Variant. Actual whitespace interpretation of upstream special
elements changes downstream meaning under a local neutralization obligation. -/
namespace CWE

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {MachineState : Type y}

abbrev ImproperWhitespaceNeutralization (m : WhitespaceSyntax Input Wire Meaning Token MachineState)
    (input : Input) : Prop := m.Failure input

theorem whitespaceNeutralization_implies_improperSpecialElementNeutralization
    {m : WhitespaceSyntax Input Wire Meaning Token MachineState} {input}
    (h : ImproperWhitespaceNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization h

end CWE
