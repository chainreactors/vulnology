namespace SourceMissingHandlerBound
open CWE.MissingHandlerSourceBoundary

def capture (caller : Caller) : Capture :=
  ⟨{ SourceMissingHandler.program with catches := [] }, caller, SourceMissingHandler.run caller⟩

end SourceMissingHandlerBound
