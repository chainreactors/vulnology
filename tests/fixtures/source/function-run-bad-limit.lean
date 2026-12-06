namespace SourceFunction

def run (request : CWE.FunctionExamples.Request) : Option CWE.FunctionExamples.Trace :=
  let usage : CWE.FunctionExamples.Usage := ⟨request.capacity, request.capacity⟩
  some ⟨.bounded, usage, request.sourceLength, CWE.FunctionExamples.written .bounded usage request.sourceLength⟩

end SourceFunction
