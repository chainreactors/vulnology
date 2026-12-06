namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true

def evaluate (key : Nat) (request : Request) : Result :=
  CWE.CookieCleartextRuntime.evaluate key mode request
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request (history.take 0)

end SourceCookieCleartext
