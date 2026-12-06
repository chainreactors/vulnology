namespace SourceParameterPop

def cleanup (input : CWE.MissingParameterPopExamples.Call) : CWE.MissingParameterPopExamples.Result :=
  if CWE.MissingParameterPopExamples.supplied input = input.expected then
    ⟨input.expected, input.stack.drop input.expected, false⟩
  else ⟨0, input.stack, true⟩

end SourceParameterPop
