namespace SourceBoundaryNeutralization

def escape (input : List Nat) : List (CWE.SyntaxToken Nat) :=
  match input with
  | [] => []
  | first :: rest => .literal first :: CWE.SyntaxToken.raw rest

end SourceBoundaryNeutralization
