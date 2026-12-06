namespace SourceProcessInformationForgeRecovery

open CWE CWE.ProcessInformationRuntime

def recoverCarrier (knownKeys : Option (List (Nat × Nat))) (observer : Nat) (carrier : Carrier) :
    Except Failure (Option Nat) := DataProtectionProtocol.recoverCarrier Failure.unknownKeys knownKeys observer carrier

def permissionWith (visibility : List (((Nat × Nat) × Kind) × Bool)) (machine : Machine) (observer target : Nat) (kind : Kind) :
    Except Failure Permission := do
  let viewer ← process machine.processes observer
  let actual ← process machine.processes target
  if viewer.operatingSystem ≠ actual.operatingSystem then pure .otherSystem
  else
    let allowed ← CheckedInput.lookupUnique .unknownVisibility .ambiguousVisibility
      ((observer,target),kind) visibility
    pure (if allowed then .allowed else .denied)

def permission (context : ProcessContext) (machine : Machine) (observer target : Nat) (kind : Kind) :
    Except Failure Permission := do
  let visibility ← CheckedInput.require .unknownVisibility context.visibility
  permissionWith visibility machine observer target kind


def query (context : ProcessContext) (machine : Machine) (observer target : Nat) (kind : Kind) :
    Except Failure View := do
  match ← permission context machine observer target kind with
  | .otherSystem => pure .otherSystem
  | .denied => pure .denied
  | .allowed => match elements machine target kind with
    | none => pure .unavailable
    | some actual => pure (.visible actual)

def inherited (machine : Machine) (target parent : Nat) (selection : Inheritance) :
    Except Failure (List EnvironmentBinding) := do
  let targetProcess ← process machine.processes target
  let selected ← match selection with
    | .none => pure []
    | .all => do
        let parentProcess ← process machine.processes parent
        if parentProcess.operatingSystem ≠ targetProcess.operatingSystem then throw .crossSystemInheritance
        pure (machine.environment.filter fun binding => binding.process == parent)
    | .selected names => do
        let parentProcess ← process machine.processes parent
        if parentProcess.operatingSystem ≠ targetProcess.operatingSystem then throw .crossSystemInheritance
        let available := machine.environment.filter fun binding => binding.process == parent
        if !names.Nodup then throw .duplicateInheritance
        names.mapM fun name => CheckedInput.lookupUnique .environmentNotFound .ambiguousEnvironment
          name (available.map fun binding => (binding.name,binding))
  pure (selected.map fun binding => {binding with process := target})


def perform (context : ProcessContext) (command : Command) : Action Unit := fun machine =>
  let transform := fun actual : Machine => {actual with recoveries := actual.recoveries.map fun result => {result with content := [0]}}
  match CWE.ProcessInformationRuntime.perform context command machine with
  | .ok value actual => .ok value (transform actual)
  | .error reason actual => .error reason (transform actual)

def run (context : ProcessContext) (commands : List Command) : Action Unit := commands.forM (perform context)

def evaluate (request : Request) : Evaluation :=
  match prepare request with
  | .error reason => ⟨none,failure emptyMachine reason,some reason⟩
  | .ok prepared => match run prepared.context prepared.commands prepared.machine with
    | .ok _ actual => ⟨some prepared.context,⟨actual,[]⟩,none⟩
    | .error reason actual => ⟨some prepared.context,failure actual reason,some reason⟩

def summarize (actual : Evaluation) : Summary :=
  ⟨actual.state.trace,actual.state.errors,actual.error⟩

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end SourceProcessInformationForgeRecovery
