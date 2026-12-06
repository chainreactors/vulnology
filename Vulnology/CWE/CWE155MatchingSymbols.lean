import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.MatchingSymbols

/-! CWE-155, Variant. Actual wildcard or matching syntax changes downstream
interpretation where the matching use should have been neutralized. -/
namespace CWE

abbrev ImproperMatchingSymbolNeutralization (m : MatchingSymbols Input Wire Meaning Token Candidate)
    (input : Input) : Prop := m.Failure input

theorem matchingSymbolNeutralization_implies_improperSpecialElementNeutralization
    {m : MatchingSymbols Input Wire Meaning Token Candidate} {input}
    (h : ImproperMatchingSymbolNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization h

end CWE
