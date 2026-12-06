namespace SourceEntityBehavior
open CWE.EntityBehaviorProtocol

def program : Program := .use (.api .enumerate) .sorted

def observe (environment : Environment) : Environment := environment

def run (available : Option Environment) (request : Request) : Result :=
  match request.first, request.second with
  | some first, some second => .used ⟨request.occurrence, .oldVersion, .api .enumerate, .sorted,
      first, second, (first, second), min first second⟩
  | none, _ => .error .missingFirst
  | _, none => .error .missingSecond

def execute (available : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.EntityBehaviorProtocol.execute run available request history

end SourceEntityBehavior
