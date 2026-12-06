namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true
def reencode (command : Command) : Command :=
  match command with
  | .issue source => .issue {source with representation := source.representation.map (fun choice => match choice with | .idealSealed _ => .publicEncoding | choice => choice)}
  | command => command

def evaluate (key : Nat) (request : Request) : Result :=
  let adapted := CWE.CookieCleartextRuntime.adaptRequest key request
  CWE.BrowserStorageRuntime.evaluate false {adapted with commands := adapted.commands.map reencode}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
