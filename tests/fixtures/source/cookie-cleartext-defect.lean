namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (key : Nat) (request : Request) : Result :=
  CWE.CookieCleartextRuntime.evaluate key mode request
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
