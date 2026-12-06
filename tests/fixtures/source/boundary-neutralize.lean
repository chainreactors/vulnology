namespace SourceBoundaryNeutralization

/-- Direct source for the approved token protocol's literal encoder. -/
def escape (input : List Nat) : List (CWE.SyntaxToken Nat) :=
  input.map CWE.SyntaxToken.literal

end SourceBoundaryNeutralization
