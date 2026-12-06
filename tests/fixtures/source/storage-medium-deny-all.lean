namespace SourceStorageMediumDenyAll

open CWE CWE.StorageMediumRuntime

def recoverCarrier (knownKeys : Option (List (Nat × Nat))) (actor : Nat)
    (carrier : Carrier) : Except Failure (Option Nat) := do
  if DataProtectionProtocol.recoverableWith [] actor carrier carrier.information then
    DataProtectionProtocol.recoverCarrier Failure.unknownKeys knownKeys actor carrier
  else
    let keys ← CheckedInput.require .unknownKeys knownKeys
    if !keys.Nodup then throw .duplicateKeyCapability
    DataProtectionProtocol.recoverCarrier Failure.unknownKeys (some keys) actor carrier

def executeImage (context : StorageMediumRuntime.Context) (world : World) (path : Path) (budget : Nat) : Except Failure Image := do
  let actual ← (FileInformationRuntime.resolveWithRoutes context.routes world.store path).mapError Failure.file
  match actual.node.body with
  | .source code =>
      let output ← (FileInformationRuntime.renderWithRoutes context.routes world.store budget code).mapError Failure.file
      pure ⟨world,⟨world.version,.file actual.node.id⟩,code,budget,output⟩
  | _ => throw (.file .notExecutable)

def allocate (context : StorageMediumRuntime.Context) (request : TypedResourceProtocol.OriginRequest) : Action Unit := do
  ofExcept ((StorageMediumOperations.validateLayouts context.heapEnvironment).mapError Failure.operation)
  let machine ← get
  let (heap,result) := TypedResourceProtocol.allocate context.heapEnvironment machine.world.heap request
  modify fun machine => {machine with world := {machine.world with heap := heap}}
  match result with
  | .originated _ => commit context {machine.world with heap := heap} .allocated
  | .error reason => throw (.heap reason)
  | _ => throw .unexpectedHeapResult

def remove (context : StorageMediumRuntime.Context) (site : Site) (event : Event) : Action Unit := do
  let machine ← get
  match site with
  | .file _ =>
      let next ← ofExcept (removeSite context machine.world site)
      commit context next event
  | .memory pointer =>
      let (heap,result) := TypedResourceProtocol.release machine.world.heap pointer
      modify fun machine => {machine with world := {machine.world with heap := heap}}
      match result with
      | .released => commit context {machine.world with heap := heap} event
      | .error reason => throw (.heap reason)
      | _ => throw .unexpectedHeapResult

def registrySet (context : StorageMediumRuntime.Context) (id : Nat) (relative : Path) (carriers : List Carrier) : Action Unit := do
  let machine ← get
  let binding ← ofExcept (registry machine.world id)
  let actual ← ofExcept (rootedValue context machine.world binding relative)
  let next ← ofExcept (writeSite context machine.world actual.site carriers)
  let registries ← ofExcept (CheckedInput.require .unknownRegistries next.registries)
  let path ← match actual.site with | .file path => pure path | _ => throw .wrongMedium
  let updated := {binding with values := (binding.values.filter fun value => value != path) ++ [path]}
  commit context {next with registries := some (registries.map fun registry =>
    if registry.id = id then updated else registry)} .registryStored

def perform (_ : StorageMediumRuntime.Context) (_ : Command) : Action Unit := throw .unknownSensitivity

def framed (position : Position) (operation : Operation) (action : Action Unit) : Action Unit := fun machine =>
  let started := {machine with
    frames := machine.frames ++ [⟨position,operation,.started⟩]
    trace := machine.trace ++ [.started position]}
  match action started with
  | .ok value actual => .ok value {actual with
      frames := actual.frames ++ [⟨position,operation,.completed⟩]
      trace := actual.trace ++ [.completed position]}
  | .error reason actual => .error reason {actual with
      frames := actual.frames ++ [⟨position,operation,.failed reason⟩]
      failureAt := some position}

def runIndexed (context : StorageMediumRuntime.Context) (commands : List (Command × Nat)) : Action Unit :=
  commands.forM fun entry =>
    framed (.command entry.2) (.command entry.1) (perform context entry.1)

def run (context : StorageMediumRuntime.Context) (commands : List Command) : Action Unit := runIndexed context commands.zipIdx

def prepare (request : Request) : Except Failure Prepared := do
  (StorageMediumOperations.validateCodec request.context.codec).mapError Failure.operation
  let store ← CheckedInput.require .unknownStore request.store
  let paths ← CheckedInput.require .unknownPaths request.filePaths
  let allocations ← CheckedInput.require .unknownAllocations request.allocations
  let world : World := ⟨0,store,paths,TypedResourceProtocol.initial,
    request.registries,request.widgets,request.passwords⟩
  validatePaths request.context world
  pure ⟨⟨world,[],[],[],[],[],[],[],[],[],none⟩,allocations⟩

def initializeStorage (context : StorageMediumRuntime.Context) (allocations : List TypedResourceProtocol.OriginRequest) : Action Unit := do
  for entry in allocations.zipIdx do
    framed (.allocation entry.2) (.allocation entry.1) (allocate context entry.1)
  framed .initialStorage .initialStorage (do emit .initialStorage; captureAll context)

def fail (machine : Machine) (reason : Failure) : StorageMediumRuntime.State :=
  ⟨{machine with trace := machine.trace ++ [.failed reason]},[reason]⟩

def stopped (request : Request) (allocations : List TypedResourceProtocol.OriginRequest)
    (position : Option Position) (reason : Failure) : Continuation :=
  match position with
  | some (.allocation index) => .allocationStopped index (allocations.drop (index + 1)) request.commands
  | some .initialStorage => .initialStorageStopped request.commands
  | some (.command index) => .commandStopped index (request.commands.drop (index + 1))
  | none => .invalidFailureTrace reason

def finishEvaluation (request : Request) (allocations : List TypedResourceProtocol.OriginRequest)
    (result : EStateM.Result Failure Machine Unit) : Evaluation :=
  match result with
  | .ok _ machine => ⟨request,.ok ⟨machine,[]⟩,none,.complete⟩
  | .error reason machine => ⟨request,.ok (fail machine reason),some reason,
      stopped request allocations machine.failureAt reason⟩

def evaluate (request : Request) : Evaluation :=
  match prepare request with
  | .error reason => ⟨request,.error reason,some reason,.admissionRejected reason⟩
  | .ok prepared => finishEvaluation request prepared.allocations
      (EStateM.bind (initializeStorage request.context prepared.allocations)
        (fun _ : Unit => run request.context request.commands) prepared.machine)

def summarize (actual : Evaluation) : Summary :=
  match actual.state with
  | .error reason => ⟨[.failed reason],[reason],actual.error,none⟩
  | .ok state => ⟨state.trace,state.errors,actual.error,state.failureAt⟩

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end SourceStorageMediumDenyAll
