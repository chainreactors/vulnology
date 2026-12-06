namespace SourcePairedDelimiters

/-- Mutation: reinterpret data codes as group delimiters. -/
def encode (input : List Nat) : List CWE.PairedDelimiterExamples.Token :=
  CWE.PairedDelimiterExamples.raw input

end SourcePairedDelimiters
