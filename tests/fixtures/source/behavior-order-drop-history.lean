namespace SourceBehaviorOrderDropHistory
open CWE.BehaviorOrderRuntime

def program : Program := ⟨.approved, .actual⟩

def evaluate (request : Request) : Evaluation := CWE.BehaviorOrderRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.BehaviorOrderRuntime.execute evaluate request []

end SourceBehaviorOrderDropHistory
