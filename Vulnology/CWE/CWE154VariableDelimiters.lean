import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE153Substitution

/-! CWE-154, Variant. Actual variableName syntax interpretation of upstream
input changes the intended downstream meaning under a local neutralization obligation. -/
namespace CWE

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {Name : Type y}

abbrev ImproperVariableNameDelimiterNeutralization (m : ExpansionSyntax Input Wire Meaning Token Name)
    (input : Input) : Prop := (m.forRole .variableName).Failure input

theorem variableNameNeutralization_implies_improperSpecialElementNeutralization
    {m : ExpansionSyntax Input Wire Meaning Token Name} {input}
    (h : ImproperVariableNameDelimiterNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization (m := m.forRole .variableName) h

end CWE
