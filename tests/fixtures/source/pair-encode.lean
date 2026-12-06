namespace SourcePairedDelimiters

/-- Preserve all input values as data, including begin/end marker codes. -/
def encode (input : List Nat) : List CWE.PairedDelimiterExamples.Token :=
  input.map CWE.PairedDelimiterExamples.Token.literal

end SourcePairedDelimiters
