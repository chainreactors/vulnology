import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE152MacroSymbols

/-! CWE-153, Variant. Actual substitution syntax interpretation of upstream
input changes the intended downstream meaning under a local neutralization obligation. -/
namespace CWE

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {Name : Type y}

abbrev ImproperSubstitutionNeutralization (m : ExpansionSyntax Input Wire Meaning Token Name)
    (input : Input) : Prop := (m.forRole .substitution).Failure input

theorem substitutionNeutralization_implies_improperSpecialElementNeutralization
    {m : ExpansionSyntax Input Wire Meaning Token Name} {input}
    (h : ImproperSubstitutionNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization (m := m.forRole .substitution) h

end CWE
