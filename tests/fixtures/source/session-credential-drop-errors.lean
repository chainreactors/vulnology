namespace SourceCredentialSessions

open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime

def mode : Mode := .allSessions

def evaluate (inventory : Option (List SessionProtocol.State)) (request : Request) : Result :=
  match SessionCredentialRuntime.evaluate mode inventory request with
  | .rejected _ _ => .completed (PasswordChangeProtocol.repaired request.change) []
  | result@(.completed _ _) => result

def operate (state : SessionProtocol.State) (request : Action) : SessionProtocol.State :=
  SessionCredentialRuntime.operate mode state request

def execute (inventory : Option (List SessionProtocol.State)) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) : Result × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate inventory request) history

end SourceCredentialSessions
