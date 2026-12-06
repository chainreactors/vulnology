namespace SourceNeutralization

/-- Unsafe source mutation: forward control markers as grammar separators. -/
def escape (input : List Nat) : List CWE.NeutralizationExamples.Symbol :=
  input.map fun value => if value = 0 then .separator else .literal value

end SourceNeutralization
