namespace SourceQuotation

/-- Mutation: quote the frame but forward control markers inside its data. -/
def encode (input : List Nat) : List CWE.NeutralizationExamples.Symbol :=
  .separator :: CWE.NeutralizationExamples.raw input ++ [.separator]

end SourceQuotation
