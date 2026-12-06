namespace SourceEntityBehavior
open CWE.EntityBehaviorProtocol

def program : Program := .use (.api .enumerate) .sorted

def observe (environment : Environment) : Environment :=
  { environment with
    minimumGuaranteed := fun entity =>
      match environment.minimumGuaranteed entity with
      | none => some true
      | some known => some known }
def run (available : Option Environment) (request : Request) : Result :=
  CWE.EntityBehaviorProtocol.run program (available.map observe) request

def execute (available : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.EntityBehaviorProtocol.execute run available request history

end SourceEntityBehavior
