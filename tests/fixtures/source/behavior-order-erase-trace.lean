namespace SourceBehaviorOrderEraseTrace
open CWE.BehaviorOrderRuntime

def program : Program := ⟨.approved, .actual⟩

def evaluate (request : Request) : Evaluation :=
  let actual := CWE.BehaviorOrderRuntime.evaluate program request
  { actual with state := { actual.state with trace := [] } }

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.BehaviorOrderRuntime.execute evaluate request history

end SourceBehaviorOrderEraseTrace
