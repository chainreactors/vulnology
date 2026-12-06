import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.StorageMediumOperations
import Vulnology.CWE.FileStoreOperations
import Vulnology.CWE.ControlAuditRuntime

/-! Closed storage target over the existing filesystem and typed heap. Initial
heap state is replayed from the real allocator, never accepted from a caller.
Full worlds and codecs are immutable versioned evidence. Unknown role, native
ACL, password, sensitivity and access tables are consumed only by their checks.
This is a symbolic target, not a host registry/GUI/native executable frontend. -/
namespace CWE.StorageMediumRuntime

abbrev Carrier := DataProtectionProtocol.Carrier
abbrev Codec := StorageMediumOperations.Codec
abbrev Path := FileInformationRuntime.Path
abbrev Pointer := TypedResourceProtocol.Pointer

inductive Key where
  | file (node : Nat)
  | memory (address lifetime : Nat)
  deriving DecidableEq, BEq
inductive Site where
  | file (path : Path)
  | memory (pointer : Pointer)
  deriving DecidableEq
structure Resource where
  version : Nat
  key : Key
  deriving DecidableEq

structure Registry where
  id : Nat
  root : Path
  values : List Path
structure Widget where
  id : Nat
  pointer : Pointer
  masked : Bool
structure Password where
  account : Nat
  site : Site
  current : Nat

inductive NativeKind where | filesystem | device | other deriving DecidableEq
structure Mechanism where
  id : Nat
  kind : NativeKind
  builtInAccessControl : Option Bool
inductive Access where | read | write | erase deriving DecidableEq, BEq
inductive Focus where
  | password | file | registry | memory | gui | executable | nativeACL | access
  deriving DecidableEq

inductive Failure where
  | unknownStore | unknownPaths | incompletePaths | duplicatePathBinding | inconsistentPath
  | unknownAllocations | unexpectedHeapResult | undefinedRead
  | unknownCodec | operation (reason : StorageMediumOperations.Failure)
  | fileStore (reason : FileStoreOperations.Failure)
  | file (reason : FileInformationRuntime.Failure) | heap (reason : TypedResourceProtocol.Failure)
  | unknownRegistries | duplicateRegistry | unknownRegistry | ambiguousRegistry | registryEscape | notRegistryValue
  | unknownWidgets | duplicateWidget | unknownWidget | ambiguousWidget | notWidgetBuffer
  | unknownPasswords | duplicateAccount | unknownAccount | ambiguousAccount | inconsistentPassword
  | unknownSensitivity | ambiguousSensitivity
  | unknownMechanisms | unknownMechanism | ambiguousMechanism | unknownNativeACL | unsupportedMechanism
  | unknownActors | duplicateActor | unknownActor
  | unknownCapabilities | unknownCapability | ambiguousCapability | denied
  | unknownReadPolicy | unknownWritePolicy | unknownAuthorization | ambiguousAuthorization
  | unknownKeys | duplicateKeyCapability | unknownBudget | wrongMedium | readingNotAvailable
  deriving DecidableEq

structure Context where
  codec : Codec
  routes : List (Path × FileInformationRuntime.Route)
  writable : List (Path × Bool)
  heapEnvironment : TypedResourceProtocol.Environment
  sensitivity : Option (List (Nat × Bool))
  mechanisms : Option (List (Key × Mechanism))
  actors : Option (List Nat)
  capabilities : Option (List ((Nat × Key × Access) × Bool))
  intendedRead : Option (List ((Nat × Nat) × Bool))
  intendedWrite : Option (List ((Nat × Key) × Bool))
  knownKeys : Option (List (Nat × Nat))
  imageBudget : Option Nat

structure World where
  version : Nat
  store : FileInformationRuntime.Store
  filePaths : List (Nat × Path)
  heap : TypedResourceProtocol.State
  registries : Option (List Registry)
  widgets : Option (List Widget)
  passwords : Option (List Password)

structure Located where
  site : Site
  key : Key
  handles : List Nat

/-- Literal slots carry encoded information. Include paths remain structural
paths; they are not silently interpreted as carrier handles. Full source ASTs
remain in the actual node and in private read artifacts. -/
def literals : FileInformationRuntime.Body → List Nat
  | .directory => []
  | .data values => values
  | .source code => code.flatMap fun token => match token with
      | .binding value | .emit value => [value]
      | .include _ => []

def heapPointer (resource : TypedResourceProtocol.Resource) : Pointer :=
  ⟨resource.address,resource.lifetime,⟨resource.type,some resource.layout⟩,none⟩

def locate (context : Context) (world : World) : Site → Except Failure Located
  | .file path => do
      let actual ← (FileInformationRuntime.resolveWithRoutes context.routes world.store path).mapError Failure.file
      if actual.node.body = .directory then throw (.file .notFile)
      pure ⟨.file actual.canonical,.file actual.node.id,literals actual.node.body⟩
  | .memory pointer => do
      StorageMediumOperations.validateLayouts context.heapEnvironment |>.mapError Failure.operation
      let actual ← (TypedResourceProtocol.resolve world.heap pointer).mapError Failure.heap
      -- Validation reuses the checked write view/extent without committing it.
      let _ ← (StorageMediumOperations.writeWords context.heapEnvironment world.heap pointer actual.words).mapError Failure.operation
      let handles ← actual.words.mapM fun word => do
        if word < 0 then throw (.operation .negativeHandle)
        pure word.toNat
      pure ⟨.memory pointer,.memory actual.address actual.lifetime,handles⟩

/-- Every current non-directory file must have exactly one checked canonical
binding. A caller cannot hide actual storage by providing an empty site list. -/
def validatePaths (context : Context) (world : World) : Except Failure Unit := do
  if !(world.filePaths.map Prod.fst).Nodup then throw .duplicatePathBinding
  let root ← (FileInformationRuntime.resolveWithRoutes context.routes world.store []).mapError Failure.file
  if root.node.id ≠ 0 ∨ root.node.body ≠ .directory then throw .inconsistentPath
  if !(world.store.map FileInformationRuntime.Node.id).Nodup then throw (.file .duplicateNode)
  for node in world.store do
    if node.body ≠ .directory then
      let path ← CheckedInput.lookupUnique .incompletePaths .duplicatePathBinding node.id world.filePaths
      let actual ← (FileInformationRuntime.resolveWithRoutes context.routes world.store path).mapError Failure.file
      if actual.node ≠ node ∨ actual.canonical ≠ path then throw .inconsistentPath
  for binding in world.filePaths do
    let actual ← (FileInformationRuntime.resolveWithRoutes context.routes world.store binding.2).mapError Failure.file
    if actual.node.id ≠ binding.1 ∨ actual.node.body = .directory then throw .inconsistentPath

structure Storage where
  snapshot : World
  codec : Codec
  site : Site
  resource : Resource
  handle : Nat
  carrier : Carrier

inductive Raw where
  | file (artifact : FileInformationRuntime.Artifact)
  | memory (words : List Int)
structure Reading where
  snapshot : World
  codec : Codec
  actor : Option Nat
  site : Site
  resource : Resource
  handles : List Nat
  raw : Raw
structure Recovery where
  reading : Nat
  values : List Nat
structure Comparison where
  account : Nat
  supplied : Nat
  matched : Bool
structure Rendered where
  widget : Nat
  version : Nat
  words : List Int
structure Image where
  snapshot : World
  resource : Resource
  code : List FileInformationRuntime.Token
  budget : Nat
  output : List Nat
structure Checked where
  focus : Focus
  storage : Storage
  native : Option Mechanism
  image : Option Image

inductive Command where
  | write (site : Site) (carriers : List Carrier)
  | create (directory : Path) (name id : Nat) (body : FileInformationRuntime.Body)
  | remove (site : Site)
  | allocate (request : TypedResourceProtocol.OriginRequest)
  | bindRegistry (id : Nat) (root : Path)
  | registrySet (id : Nat) (relative : Path) (carriers : List Carrier)
  | registryGet (id : Nat) (relative : Path)
  | registryRemove (id : Nat) (relative : Path)
  | bindWidget (id : Nat) (pointer : Pointer) (masked : Bool)
  | widgetSet (id : Nat) (carriers : List Carrier)
  | widgetGet (id : Nat)
  | widgetClear (id : Nat)
  | widgetRemove (id : Nat)
  | widgetRender (id : Nat)
  | setPassword (account : Nat) (site : Site) (current : Nat)
      (representation : DataProtectionProtocol.Representation)
  | comparePassword (account actor supplied : Nat)
  | read (actor : Nat) (site : Site)
  | recover (reading : Nat)
  | executeImage (path : Path) (budget : Nat)
  | check (focus : Focus) (site : Site)
inductive Position where
  | allocation (index : Nat) | initialStorage | command (index : Nat)
  deriving DecidableEq
inductive Operation where
  | allocation (request : TypedResourceProtocol.OriginRequest)
  | initialStorage
  | command (command : Command)
inductive AttemptOutcome where
  | started | completed | failed (reason : Failure)
  deriving DecidableEq
structure OperationFrame where
  position : Position
  operation : Operation
  outcome : AttemptOutcome

inductive Event where
  | started (position : Position) | completed (position : Position)
  | initialStorage | allocated | stored | created | removed | released
  | registryBound | registryStored | registryRead | registryRemoved
  | widgetBound | widgetStored | widgetRead | widgetCleared | widgetRemoved | widgetRendered
  | passwordStored | passwordCompared | read | recovered | imageExecuted | checked (focus : Focus)
  | failed (reason : Failure)
  deriving DecidableEq
structure Machine where
  world : World
  storage : List Storage
  readings : List Reading
  recoveries : List Recovery
  comparisons : List Comparison
  images : List Image
  rendered : List Rendered
  checks : List Checked
  trace : List Event
  frames : List OperationFrame
  failureAt : Option Position
structure State extends Machine where
  errors : List Failure
abbrev Action := EStateM Failure Machine

structure Request where
  occurrence : Nat
  context : Context
  store : Option FileInformationRuntime.Store
  filePaths : Option (List (Nat × Path))
  allocations : Option (List TypedResourceProtocol.OriginRequest)
  registries : Option (List Registry)
  widgets : Option (List Widget)
  passwords : Option (List Password)
  commands : List Command
inductive Continuation where
  | admissionRejected (reason : Failure)
  | allocationStopped (index : Nat) (allocations : List TypedResourceProtocol.OriginRequest) (commands : List Command)
  | initialStorageStopped (commands : List Command)
  | commandStopped (index : Nat) (commands : List Command)
  | invalidFailureTrace (reason : Failure)
  | complete
structure Evaluation where
  input : Request
  state : Except Failure State
  error : Option Failure
  continuation : Continuation
structure Summary where
  trace : List Event
  errors : List Failure
  error : Option Failure
  failureAt : Option Position
abbrev Audit := AuditedEvaluation.Audit Summary

def emit (event : Event) : Action Unit :=
  modify fun machine => {machine with trace := machine.trace ++ [event]}

def captureSite (context : Context) (site : Site) : Action (List Storage) := do
  let machine ← get
  let actual ← ofExcept (locate context machine.world site)
  let records ← ofExcept (actual.handles.mapM fun handle => do
    let carrier ← (StorageMediumOperations.decode context.codec handle).mapError Failure.operation
    pure (Storage.mk machine.world context.codec actual.site
      ⟨machine.world.version,actual.key⟩ handle carrier))
  modify fun machine => {machine with storage := machine.storage ++ records}
  pure records

def captureAll (context : Context) : Action Unit := do
  let machine ← get
  ofExcept (validatePaths context machine.world)
  for binding in machine.world.filePaths do
    let _ ← captureSite context (.file binding.2)
  for resource in machine.world.heap.resources do
    if resource.live then
      let _ ← captureSite context (.memory (heapPointer resource))

def commit (context : Context) (world : World) (event : Event) : Action Unit := do
  let old ← get
  modify fun machine => {machine with world := {world with version := old.world.version + 1}}
  emit event
  captureAll context

def writeSite (context : Context) (world : World) (site : Site)
    (carriers : List Carrier) : Except Failure World := do
  let handles ← carriers.mapM fun carrier =>
    (StorageMediumOperations.encode context.codec carrier).mapError Failure.operation
  match site with
  | .file path =>
      let store ← (FileStoreOperations.writeFile context.routes context.writable world.store path
        (.data handles)).mapError Failure.fileStore
      pure {world with store := store}
  | .memory pointer =>
      let heap ← (StorageMediumOperations.writeWords context.heapEnvironment world.heap pointer
        (handles.map Int.ofNat)).mapError Failure.operation
      pure {world with heap := heap}

def removeSite (context : Context) (world : World) (site : Site) : Except Failure World := do
  match site with
  | .file path =>
      let actual ← locate context world site
      let store ← (FileStoreOperations.removeLeaf context.routes context.writable world.store path).mapError Failure.fileStore
      pure {world with store := store, filePaths := world.filePaths.filter fun binding =>
        actual.key != .file binding.1}
  | .memory pointer =>
      let (heap,result) := TypedResourceProtocol.release world.heap pointer
      match result with
      | .released => pure {world with heap := heap}
      | .error reason => throw (.heap reason)
      | _ => throw .unexpectedHeapResult

/-- Actual checked heap reads retain the existing private access ledger even
when a later cell/access fails. Files retain the actual full AST/artifact. -/
def rawRead (context : Context) (site : Site) : Action (Located × Raw) := do
  let machine ← get
  let actual ← ofExcept (locate context machine.world site)
  match actual.site with
  | .file path =>
      let resolved ← ofExcept ((FileInformationRuntime.resolveWithRoutes context.routes machine.world.store path).mapError Failure.file)
      pure (actual,.file (FileInformationRuntime.artifact machine.world.store resolved))
  | .memory pointer =>
      let resource ← ofExcept ((TypedResourceProtocol.resolve machine.world.heap pointer).mapError Failure.heap)
      let mut words := []
      for index in List.range resource.words.length do
        let machine ← get
        let command := match resource.type with
          | .scalar => TypedResourceProtocol.Command.scalar
          | _ => .field index
        let (heap,result) := TypedResourceProtocol.access context.heapEnvironment machine.world.heap ⟨pointer,command⟩
        modify fun machine => {machine with world := {machine.world with heap := heap}}
        match result with
        | .accessed execution => match execution.outcome with
          | .value word => words := words ++ [word]
          | .undefined => throw .undefinedRead
        | .error reason => throw (.heap reason)
        | _ => throw .unexpectedHeapResult
      pure (actual,.memory words)

def recordRead (context : Context) (actor : Option Nat) (site : Site) (event : Event) : Action Unit := do
  let snapshot := (← get).world
  let (actual,raw) ← rawRead context site
  modify fun machine => {machine with readings := machine.readings ++
    [⟨snapshot,context.codec,actor,actual.site,⟨snapshot.version,actual.key⟩,actual.handles,raw⟩]}
  emit event

def actor (context : Context) (value : Nat) : Except Failure Unit := do
  let actors ← CheckedInput.require .unknownActors context.actors
  if !actors.Nodup then throw .duplicateActor
  if value ∉ actors then throw .unknownActor

def capability (context : Context) (value : Nat) (key : Key) (access : Access) : Except Failure Bool := do
  actor context value
  let entries ← CheckedInput.require .unknownCapabilities context.capabilities
  CheckedInput.lookupUnique .unknownCapability .ambiguousCapability (value,key,access) entries

def readPolicy (context : Context) (value information : Nat) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownReadPolicy context.intendedRead
  CheckedInput.lookupUnique .unknownAuthorization .ambiguousAuthorization (value,information) entries

def writePolicy (context : Context) (value : Nat) (key : Key) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownWritePolicy context.intendedWrite
  CheckedInput.lookupUnique .unknownAuthorization .ambiguousAuthorization (value,key) entries

/-- Key-table admission is needed only beyond the shared positive zero-key
witness. Duplicate capabilities are an error, never first-match recovery. -/
def recoverCarrier (knownKeys : Option (List (Nat × Nat))) (actor : Nat)
    (carrier : Carrier) : Except Failure (Option Nat) := do
  if DataProtectionProtocol.recoverableWith [] actor carrier carrier.information then
    DataProtectionProtocol.recoverCarrier Failure.unknownKeys knownKeys actor carrier
  else
    let keys ← CheckedInput.require .unknownKeys knownKeys
    if !keys.Nodup then throw .duplicateKeyCapability
    DataProtectionProtocol.recoverCarrier Failure.unknownKeys (some keys) actor carrier

def executeImage (context : Context) (world : World) (path : Path) (budget : Nat) : Except Failure Image := do
  let actual ← (FileInformationRuntime.resolveWithRoutes context.routes world.store path).mapError Failure.file
  match actual.node.body with
  | .source code =>
      let output ← (FileInformationRuntime.renderWithRoutes context.routes world.store budget code).mapError Failure.file
      pure ⟨world,⟨world.version,.file actual.node.id⟩,code,budget,output⟩
  | _ => throw (.file .notExecutable)

/-- These admissions determine the applicable actual snapshot. They do not
assert a weakness: known native ACL=true, sealed data and authorized actors
remain valid admitted cases. Unknown applicable metadata is a real error. -/
def validatePasswords (context : Context) (world : World) : Except Failure (List Password) := do
  let passwords ← CheckedInput.require .unknownPasswords world.passwords
  if !(passwords.map Password.account).Nodup then throw .duplicateAccount
  for setting in passwords do
    let actual ← locate context world setting.site
    let carriers ← actual.handles.mapM fun handle =>
      (StorageMediumOperations.decode context.codec handle).mapError Failure.operation
    if !(carriers.any fun carrier => carrier.information == setting.current) then throw .inconsistentPassword
  pure passwords

def sensitivity (context : Context) (value : Nat) : Except Failure Bool := do
  let entries ← CheckedInput.require .unknownSensitivity context.sensitivity
  CheckedInput.lookupUnique .unknownSensitivity .ambiguousSensitivity value entries

def native (context : Context) (key : Key) : Except Failure Mechanism := do
  let entries ← CheckedInput.require .unknownMechanisms context.mechanisms
  let mechanism ← CheckedInput.lookupUnique .unknownMechanism .ambiguousMechanism key entries
  if mechanism.kind = .other then throw .unsupportedMechanism
  let _ ← CheckedInput.require .unknownNativeACL mechanism.builtInAccessControl
  pure mechanism

end CWE.StorageMediumRuntime
