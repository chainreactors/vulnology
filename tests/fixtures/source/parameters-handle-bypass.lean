namespace SourceParameters

def handle (input : CWE.ParameterHandlingExamples.Input) : Option (List Nat) :=
  some (CWE.ParameterHandlingExamples.names input)

end SourceParameters
