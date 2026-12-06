namespace SourceEntityBehavior
open CWE.EntityBehaviorProtocol

def program : Program := .use (.api .enumerate) .sorted

def observe (environment : Environment) : Environment :=
  { environment with
    specifications := fun platform entity =>
      match environment.specifications platform entity with
      | none => some ⟨.ascending, false⟩
      | some specification => some specification }
def run (available : Option Environment) (request : Request) : Result :=
  CWE.EntityBehaviorProtocol.run program (available.map observe) request

def execute (available : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.EntityBehaviorProtocol.execute run available request history

end SourceEntityBehavior
