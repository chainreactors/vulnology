import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.ExpansionSyntax

/-! CWE-152, Variant. Actual macro syntax interpretation of upstream
input changes the intended downstream meaning under a local neutralization obligation. -/
namespace CWE

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {Name : Type y}

abbrev ImproperMacroSymbolNeutralization (m : ExpansionSyntax Input Wire Meaning Token Name)
    (input : Input) : Prop := (m.forRole .macro).Failure input

theorem macroNeutralization_implies_improperSpecialElementNeutralization
    {m : ExpansionSyntax Input Wire Meaning Token Name} {input}
    (h : ImproperMacroSymbolNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization (m := m.forRole .macro) h

end CWE
