namespace SourcePartialString

open CWE.PartialStringRuntime

def program : Program := ⟨.compare (some .full), .actual⟩

def evaluate (request : Request) : Evaluation :=
  match request.left with
  | none => CWE.PartialStringRuntime.evaluate program { request with left := some [] }
  | some _ => CWE.PartialStringRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.PartialStringRuntime.execute evaluate request history

end SourcePartialString
