namespace SourceMissingHandlerBound
open CWE.MissingHandlerSourceBoundary

def capture (caller : Caller) : Capture :=
  ⟨SourceMissingHandler.program, { caller with caller := caller.caller + 1 }, SourceMissingHandler.run caller⟩

end SourceMissingHandlerBound
