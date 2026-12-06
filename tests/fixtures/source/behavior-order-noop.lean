namespace SourceBehaviorOrderNoop
open CWE.BehaviorOrderRuntime

def program : Program := ⟨.noop, .actual⟩

def evaluate (request : Request) : Evaluation := CWE.BehaviorOrderRuntime.evaluate program request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.BehaviorOrderRuntime.execute evaluate request history

end SourceBehaviorOrderNoop
