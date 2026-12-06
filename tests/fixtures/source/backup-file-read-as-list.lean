namespace SourceBackupFile
open CWE.BackupFileRuntime

def step (context : CWE.BackupFileRuntime.Context) (index : Nat) (input : Input) : Action Unit :=
  CWE.BackupFileRuntime.dispatch context index input

def evaluate (available : Option CWE.BackupFileRuntime.Context) (request : Request) (state : Machine) : Machine :=
  let commands := request.commands.map fun inputs => inputs.map fun input => match input with
    | .read reference actor => .list reference actor | other => other
  CWE.BackupFileRuntime.evaluate available {request with commands := commands} state

def execute (available : Option CWE.BackupFileRuntime.Context) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.BackupFileRuntime.execute available request state history

def capture (store : Store) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  CWE.BackupFileRuntime.capture store history invocations

end SourceBackupFile
