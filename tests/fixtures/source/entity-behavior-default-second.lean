namespace SourceEntityBehavior
open CWE.EntityBehaviorProtocol

def program : Program := .use (.api .enumerate) .sorted

def observe (environment : Environment) : Environment := environment

def run (available : Option Environment) (request : Request) : Result :=
  CWE.EntityBehaviorProtocol.run program (available.map observe) { request with second := some (request.second.getD 0) }

def execute (available : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.EntityBehaviorProtocol.execute run available request history

end SourceEntityBehavior
