import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken

/-! Comment syntax reports the content it actually discards or rejects.
A delimiter spelling without its same-message parser effect is insufficient. -/
namespace CWE

inductive CommentEffect (Token : Type u) where
  | suppressed (content : List Token)
  | malformed (content : List Token)
  deriving DecidableEq

abbrev CommentDelimiters (Input : Type u) (Wire : Type v) (Meaning : Type w) (Token : Type x) :=
  InterpretedSyntax Input Wire Meaning Token (CommentEffect Token)

end CWE
