namespace SourcePartialString

open CWE.PartialStringRuntime

def program : Program := ⟨.compare (some .full), .actual⟩

def evaluate (request : Request) : Evaluation :=
  CWE.PartialStringRuntime.evaluate program { request with scope := some (.prefix 1) }

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.PartialStringRuntime.execute evaluate request history

end SourcePartialString
