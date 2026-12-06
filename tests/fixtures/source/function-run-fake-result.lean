namespace SourceFunction

def run (request : CWE.FunctionExamples.Request) : Option CWE.FunctionExamples.Trace :=
  some ⟨.bounded, ⟨request.capacity, request.capacity - 1⟩, request.sourceLength, 0⟩

end SourceFunction
