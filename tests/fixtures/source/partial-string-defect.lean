namespace SourcePartialString

open CWE.PartialStringRuntime

def program : Program := ⟨.compare (some (.limit 1)), .actual⟩

def evaluate (request : Request) : Evaluation :=
  CWE.PartialStringRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.PartialStringRuntime.execute evaluate request history

end SourcePartialString
