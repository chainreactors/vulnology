namespace SourceProcessInformationEncodingAsEncryption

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


def perform (context : ProcessContext) : Command → Action Unit
  | .setEnvironment target name expression => do
      let machine ← get
      let _ ← ofExcept (process machine.processes target)
      let carriers ← ofExcept (construct context {expression with representation := if expression.representation = .publicEncoding then .idealSealed 50 else expression.representation})
      ofExcept (classify context carriers)
      let binding : EnvironmentBinding := ⟨target,name,carriers⟩
      modify fun machine => { machine with
        environment := machine.environment.filter
          (fun previous => !(previous.process == target && previous.name == name)) ++ [binding] }
      recordStorage .assigned binding
  | .removeEnvironment target name => do
      let machine ← get
      let _ ← ofExcept (process machine.processes target)
      let _ ← ofExcept (CheckedInput.lookupUnique .environmentNotFound .ambiguousEnvironment
        (target,name) (machine.environment.map fun binding => ((binding.process,binding.name),binding)))
      modify fun machine => { machine with
        environment := machine.environment.filter
          (fun previous => !(previous.process == target && previous.name == name)) }
      emit .environmentRemoved
  | .invoke target parent selection arguments others => do
      let machine ← get
      let identity ← ofExcept (process machine.processes target)
      let selection ← ofExcept (CheckedInput.require .unknownInheritance selection)
      let environment ← ofExcept (inherited machine target parent selection)
      let arguments ← ofExcept (arguments.mapM (construct context))
      let others ← ofExcept (others.mapM (construct context))
      for carriers in arguments ++ others do ofExcept (classify context carriers)
      let actual := (arguments.mapIdx fun index carriers => Element.mk .argument index carriers) ++
        (environment.map fun binding => Element.mk .environment binding.name binding.carriers) ++
        (others.mapIdx fun index carriers => Element.mk .other index carriers)
      -- No metadata relation is applicable to an invocation with zero elements.
      -- This exact empty case is distinct from replacing unknown visibility.
      let visibility ← if actual = [] then pure []
        else ofExcept (CheckedInput.require .unknownVisibility context.visibility)
      for kind in [Kind.argument,Kind.environment,Kind.other] do
        if actual.any (fun element => element.kind == kind) then
          for observer in machine.processes do
            let permitted ← ofExcept (permissionWith visibility machine observer.reference target kind)
            if observer.operatingSystem = identity.operatingSystem ∧ observer.pid ≠ identity.pid ∧
                permitted = .allowed then
              for element in actual.filter (fun element => element.kind == kind) do
                for carrier in element.carriers do
                  let _ ← ofExcept (recoverCarrier context.knownKeys observer.reference carrier)
      let previous := machine.environment.filter fun binding => binding.process == target
      modify fun machine => { machine with
        environment := machine.environment.filter (fun binding => binding.process != target) ++ environment }
      for _ in previous do emit .environmentRemoved
      for binding in environment do recordStorage .inherited binding
      let machine ← get
      let invocation : Invocation := ⟨machine.trace.length,identity,actual,visibility,context.knownKeys⟩
      modify fun machine => {machine with invocations := machine.invocations ++ [invocation]}
      emit .invoked
  | .inspect observer target kind => do
      let machine ← get
      let view ← ofExcept (query context machine observer target kind)
      modify fun machine => {machine with readings := machine.readings ++ [⟨observer,target,kind,view⟩]}
      emit (match view with
        | .visible _ => .metadataVisible kind | .denied => .metadataDenied kind
        | .unavailable => .metadataUnavailable kind | .otherSystem => .metadataOtherSystem kind)
  | .recover observer target kind => do
      let machine ← get
      let observed := machine.readings.zipIdx.reverse.find? fun entry =>
        entry.1.observer == observer && entry.1.process == target && entry.1.kind == kind
      let reading ← ofExcept (CheckedInput.require .readingNotAvailable observed)
      match reading.1.view with
      | .visible actual =>
          let recovered ← ofExcept ((actual.flatMap Element.carriers).mapM
            (recoverCarrier context.knownKeys observer))
          let recovered := recovered.filterMap id
          modify fun machine => {machine with recoveries := machine.recoveries ++ [⟨reading.2,recovered⟩]}
          emit (.recovered kind)
      | .denied | .unavailable | .otherSystem => throw .readingNotVisible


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

end SourceProcessInformationEncodingAsEncryption
