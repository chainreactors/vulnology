namespace SourceParameterPop

def cleanup (input : CWE.MissingParameterPopExamples.Call) : CWE.MissingParameterPopExamples.Result :=
  ⟨input.expected, input.stack.drop input.expected, false⟩

end SourceParameterPop
