namespace SourceFunction

def run (request : CWE.FunctionExamples.Request) : Option CWE.FunctionExamples.Trace :=
  let usage : CWE.FunctionExamples.Usage := ⟨request.capacity, 0⟩
  some ⟨.unbounded, usage, request.sourceLength, CWE.FunctionExamples.written .unbounded usage request.sourceLength⟩

end SourceFunction
