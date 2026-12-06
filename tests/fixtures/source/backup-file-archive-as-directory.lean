namespace SourceBackupFile
open CWE.BackupFileRuntime

def step (context : CWE.BackupFileRuntime.Context) (index : Nat) (input : Input) : Action Unit :=
  CWE.BackupFileRuntime.dispatch context index input

def evaluate (available : Option CWE.BackupFileRuntime.Context) (request : Request) (state : Machine) : Machine :=
  CWE.BackupFileRuntime.evaluate available request state

def execute (available : Option CWE.BackupFileRuntime.Context) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.BackupFileRuntime.execute available request state history

def capture (store : Store) (history : List Audit) (invocations : List Invocation) : ActualRun :=
  let rewritten := invocations.map fun invocation =>
    let commands := invocation.request.commands.map fun inputs => inputs.map fun input => match input with
      | .copy request => .copy {request with target := match request.target with
          | .archive path => .directory path | other => other}
      | other => other
    {invocation with request := {invocation.request with commands := commands}}
  CWE.BackupFileRuntime.capture store history rewritten

end SourceBackupFile
