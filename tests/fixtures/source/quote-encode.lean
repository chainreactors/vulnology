namespace SourceQuotation

/-- Quote a complete frame and reuse the existing literal encoder for its data. -/
def encode (input : List Nat) : List CWE.NeutralizationExamples.Symbol :=
  .separator :: CWE.NeutralizationExamples.quoted input ++ [.separator]

end SourceQuotation
