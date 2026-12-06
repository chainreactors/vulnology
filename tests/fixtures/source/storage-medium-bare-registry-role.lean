namespace SourceStorageMediumBareRegistryRole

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

def perform (context : StorageMediumRuntime.Context) : Command → Action Unit
  | .write site carriers => do
      let world ← ofExcept (writeSite context (← get).world site carriers)
      commit context world .stored
  | .create directory name id body => do
      let machine ← get
      let parent ← ofExcept ((FileInformationRuntime.resolveWithRoutes context.routes machine.world.store directory).mapError Failure.file)
      let store ← ofExcept ((FileStoreOperations.createFile context.routes context.writable machine.world.store
        directory name id body).mapError Failure.fileStore)
      commit context {machine.world with store := store, filePaths := machine.world.filePaths ++ [(id,parent.canonical ++ [name])]} .created
  | .remove site => remove context site .removed
  | .allocate request => allocate context request
  | .bindRegistry id path => do
      let machine ← get
      let registries ← ofExcept (CheckedInput.require .unknownRegistries machine.world.registries)
      if !(registries.map Registry.id).Nodup then throw .duplicateRegistry
      if registries.any (fun registry => registry.id == id) then throw .duplicateRegistry
      let root ← ofExcept ((FileInformationRuntime.resolveWithRoutes context.routes machine.world.store path).mapError Failure.file)
      if root.node.body ≠ .directory then throw (.file .notDirectory)
      commit context {machine.world with registries := some (registries ++ [⟨id,root.canonical,[]⟩])} .registryBound
  | .registrySet id relative carriers => registrySet context id relative carriers
  | .registryGet id relative => do
      let machine ← get
      let binding ← ofExcept (registry machine.world id)
      let actual ← ofExcept (registryValue context machine.world binding relative)
      recordRead context none actual.site .registryRead
  | .registryRemove id relative => do
      let machine ← get
      let binding ← ofExcept (registry machine.world id)
      let actual ← ofExcept (registryValue context machine.world binding relative)
      let next ← ofExcept (removeSite context machine.world actual.site)
      let registries ← ofExcept (CheckedInput.require .unknownRegistries next.registries)
      let path ← match actual.site with | .file path => pure path | _ => throw .wrongMedium
      let updated := {binding with values := binding.values.filter fun value => value != path}
      commit context {next with registries := some (registries.map fun registry =>
        if registry.id = id then updated else registry)} .registryRemoved
  | .bindWidget id pointer masked => do
      let machine ← get
      let widgets ← ofExcept (CheckedInput.require .unknownWidgets machine.world.widgets)
      if !(widgets.map Widget.id).Nodup then throw .duplicateWidget
      if widgets.any (fun widget => widget.id == id) then throw .duplicateWidget
      let _ ← ofExcept (locate context machine.world (.memory pointer))
      commit context {machine.world with widgets := some (widgets ++ [⟨id,pointer,masked⟩])} .widgetBound
  | .widgetSet id carriers => do
      let machine ← get
      let widget ← ofExcept (widget machine.world id)
      let next ← ofExcept (writeSite context machine.world (.memory widget.pointer) carriers)
      commit context next .widgetStored
  | .widgetGet id => do
      let widget ← ofExcept (widget (← get).world id)
      recordRead context none (.memory widget.pointer) .widgetRead
  | .widgetClear id => do
      let machine ← get
      let widget ← ofExcept (widget machine.world id)
      let actual ← ofExcept (locate context machine.world (.memory widget.pointer))
      let next ← ofExcept (writeSite context machine.world (.memory widget.pointer)
        (List.replicate actual.handles.length (.clear 0)))
      commit context next .widgetCleared
  | .widgetRemove id => do
      let machine ← get
      let binding ← ofExcept (widget machine.world id)
      let widgets ← ofExcept (CheckedInput.require .unknownWidgets machine.world.widgets)
      -- Remove the facade binding and release its actual current resource in
      -- one committed version. Release is not physical RAM zeroization.
      let (heap,result) := TypedResourceProtocol.release machine.world.heap binding.pointer
      modify fun machine => {machine with world := {machine.world with heap := heap}}
      match result with
      | .released => commit context {machine.world with heap := heap, widgets := some (widgets.filter fun widget => widget.id != id)} .widgetRemoved
      | .error reason => throw (.heap reason)
      | _ => throw .unexpectedHeapResult
  | .widgetRender id => do
      let binding ← ofExcept (widget (← get).world id)
      let (_,raw) ← rawRead context (.memory binding.pointer)
      match raw with
      | .memory words =>
          let output := if binding.masked then List.replicate words.length 0 else words
          modify fun machine => {machine with rendered := machine.rendered ++ [⟨id,machine.world.version,output⟩]}
          emit .widgetRendered
      | _ => throw .wrongMedium
  | .setPassword account site current representation => do
      let machine ← get
      let passwords ← ofExcept (CheckedInput.require .unknownPasswords machine.world.passwords)
      if !(passwords.map Password.account).Nodup then throw .duplicateAccount
      let next ← ofExcept (writeSite context machine.world site [DataProtectionProtocol.represent representation current])
      let actual ← ofExcept (locate context next site)
      let updated := (passwords.filter fun setting => setting.account != account) ++ [⟨account,actual.site,current⟩]
      commit context {next with passwords := some updated} .passwordStored
  | .comparePassword account actor supplied => do
      let machine ← get
      let passwords ← ofExcept (validatePasswords context machine.world)
      let setting ← ofExcept (CheckedInput.lookupUnique .unknownAccount .ambiguousAccount account
        (passwords.map fun setting => (setting.account,setting)))
      ofExcept (StorageMediumRuntime.actor context actor)
      recordRead context (some actor) setting.site .read
      let actual ← ofExcept (locate context (← get).world setting.site)
      let values ← ofExcept (actual.handles.mapM fun handle => do
        let carrier ← (StorageMediumOperations.decode context.codec handle).mapError Failure.operation
        recoverCarrier context.knownKeys actor carrier)
      let matched := decide (supplied ∈ values.filterMap id ∧ supplied = setting.current)
      modify fun machine => {machine with comparisons := machine.comparisons ++ [⟨account,supplied,matched⟩]}
      emit .passwordCompared
  | .read actor site => do
      let actual ← ofExcept (locate context (← get).world site)
      let allowed ← ofExcept (capability context actor actual.key .read)
      if !allowed then throw .denied
      recordRead context (some actor) actual.site .read
  | .recover index => do
      let reading ← ofExcept (CheckedInput.require .readingNotAvailable (← get).readings[index]?)
      let actor ← ofExcept (CheckedInput.require .unknownActor reading.actor)
      let values ← ofExcept (reading.handles.mapM fun handle => do
        let carrier ← (StorageMediumOperations.decode reading.codec handle).mapError Failure.operation
        recoverCarrier context.knownKeys actor carrier)
      modify fun machine => {machine with recoveries := machine.recoveries ++ [⟨index,values.filterMap id⟩]}
      emit .recovered
  | .executeImage path budget => do
      let image ← ofExcept (executeImage context (← get).world path budget)
      modify fun machine => {machine with images := machine.images ++ [image]}
      emit .imageExecuted
  | .check focus site => do
      let records ← captureSite context site
      for storage in records do
        let checked ← if focus = .registry then pure ⟨focus,storage,none,none⟩ else validateCheck context focus storage
        modify fun machine => {machine with checks := machine.checks ++ [checked]}
        emit (.checked focus)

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

end SourceStorageMediumBareRegistryRole
