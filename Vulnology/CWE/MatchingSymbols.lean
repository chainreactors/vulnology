import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken

/-! Matching effects retain both the actual candidate domain and selected values.
They describe the same interpreted pattern, not merely an asterisk in input. -/
namespace CWE

structure MatchEffect (Candidate : Type u) where
  tested : List Candidate
  selected : List Candidate
  deriving DecidableEq

abbrev MatchingSymbols (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Token : Type x) (Candidate : Type y) := InterpretedSyntax Input Wire Meaning Token (MatchEffect Candidate)

end CWE
