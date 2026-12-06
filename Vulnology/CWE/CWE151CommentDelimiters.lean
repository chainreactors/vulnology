import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CommentDelimiters

/-! CWE-151, Variant. Actual comment interpretation of upstream special elements
changes downstream meaning where comment syntax must have been neutralized. -/
namespace CWE

abbrev ImproperCommentDelimiterNeutralization (m : CommentDelimiters Input Wire Meaning Token)
    (input : Input) : Prop := m.Failure input

theorem commentDelimiterNeutralization_implies_improperSpecialElementNeutralization
    {m : CommentDelimiters Input Wire Meaning Token} {input}
    (h : ImproperCommentDelimiterNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  interpretedSyntaxFailure_implies_improperSpecialElementNeutralization h

end CWE
