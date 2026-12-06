namespace SourceBackupFile
open CWE.BackupFileRuntime

def step (context : CWE.BackupFileRuntime.Context) (index : Nat) (input : Input) : Action Unit :=
  CWE.BackupFileRuntime.dispatch context index input

def evaluate (available : Option CWE.BackupFileRuntime.Context) (request : Request) (state : Machine) : Machine :=
  CWE.BackupFileRuntime.evaluate available request state

def execute (available : Option CWE.BackupFileRuntime.Context) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => CWE.AuditedEvaluation.record (fun result => {summary result with trace := []})
      request.occurrence (CWE.BackupFileRuntime.evaluate available request state) history

def capture (store : Store) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.BackupFileRuntime.capture store history invocations

end SourceBackupFile
