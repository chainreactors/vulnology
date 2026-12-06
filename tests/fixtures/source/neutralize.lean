namespace SourceNeutralization

/-- Direct source for a token-level data encoder. The grammar and Symbol type
come from the approved neutralization module, not from an external language. -/
def escape (input : List Nat) : List CWE.NeutralizationExamples.Symbol :=
  input.map CWE.NeutralizationExamples.Symbol.literal

end SourceNeutralization
