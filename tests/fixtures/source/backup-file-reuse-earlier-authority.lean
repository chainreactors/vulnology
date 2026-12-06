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
  let rewritten := match invocations with
    | [] => []
    | first :: rest => first :: (rest.map fun invocation =>
        let available := match first.available,invocation.available with
          | some original,some current => some {current with containerIntent := original.containerIntent}
          | _,_ => invocation.available
        {invocation with available := available})
  CWE.BackupFileRuntime.capture store history rewritten

end SourceBackupFile
