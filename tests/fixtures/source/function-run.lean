namespace SourceFunction

def run (request : CWE.FunctionExamples.Request) : Option CWE.FunctionExamples.Trace :=
  if request.capacity = 0 then none
  else
    let usage : CWE.FunctionExamples.Usage := ⟨request.capacity, request.capacity - 1⟩
    some ⟨.bounded, usage, request.sourceLength, CWE.FunctionExamples.written .bounded usage request.sourceLength⟩

end SourceFunction
