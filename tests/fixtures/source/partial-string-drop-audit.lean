namespace SourcePartialString

open CWE.PartialStringRuntime

def program : Program := ⟨.compare (some .full), .actual⟩

def evaluate (request : Request) : Evaluation :=
  CWE.PartialStringRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  (evaluate request, history)

end SourcePartialString
