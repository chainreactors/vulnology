namespace SourceMissingHandlerBound
open CWE.MissingHandlerSourceBoundary

def capture (caller : Caller) : Capture :=
  ⟨SourceMissingHandler.program, caller, SourceMissingHandler.run caller⟩

end SourceMissingHandlerBound
