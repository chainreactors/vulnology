namespace SourceNeutralization
def escape (input : List Nat) : List CWE.NeutralizationExamples.Symbol :=
  match input with
  | [] => []
  | first :: rest => .literal first :: CWE.NeutralizationExamples.raw rest
end SourceNeutralization
