import Vulnology.CWE.ProcessInformationModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput

/-! Closed symbolic process-information target. Process identities are a static
canonical table: both refs and (OS,pid) pairs must be unique. Invocation models
exec/program invocation at an existing identity; there is no exit, PID reuse,
ref reuse or claim of a real operating-system implementation. Actual carrier
payloads stay in semantic state/effects, separate from redacted trace/audit. -/
namespace CWE.ProcessInformationRuntime

abbrev Carrier := DataProtectionProtocol.Carrier
abbrev Expr := InformationExposureRuntime.Expr

inductive Kind where | argument | environment | other deriving DecidableEq

structure Process where
  reference : Nat
  operatingSystem : Nat
  pid : Nat
  deriving DecidableEq

/-- Environment keys and values are distinct. A value can contain multiple
actual carriers, all interpreted by the existing DataProtectionProtocol. -/
structure EnvironmentBinding where
  process : Nat
  name : Nat
  carriers : List Carrier
  deriving DecidableEq

structure Element where
  kind : Kind
  slot : Nat
  carriers : List Carrier
  deriving DecidableEq

structure Invocation where
  occurrence : Nat
  process : Process
  elements : List Element
  visibility : List (((Nat × Nat) × Kind) × Bool)
  knownKeys : Option (List (Nat × Nat))
  deriving DecidableEq

inductive StorageOrigin where | initial | assigned | inherited deriving DecidableEq

structure Storage where
  occurrence : Nat
  process : Process
  name : Nat
  carriers : List Carrier
  origin : StorageOrigin
  deriving DecidableEq

abbrev Representation := DataProtectionProtocol.Representation

structure Expression where
  content : Expr
  representation : Representation
  deriving DecidableEq

/-- Inheritance is an explicit selection over the actual parent environment.
An unknown plan is not converted to inherit-none or inherit-all. -/
inductive Inheritance where
  | none | all | selected (names : List Nat)
  deriving DecidableEq

inductive Command where
  | setEnvironment (process name : Nat) (expression : Expression)
  | removeEnvironment (process name : Nat)
  | invoke (process parent : Nat) (inheritance : Option Inheritance)
      (arguments others : List Expression)
  | inspect (observer process : Nat) (kind : Kind)
  | recover (observer process : Nat) (kind : Kind)
  deriving DecidableEq

inductive Failure where
  | unknownProcesses | unknownEnvironment | unknownCommands | unknownValues
  | unknownSensitivity | ambiguousSensitivity | unknownVisibility | ambiguousVisibility
  | unknownKeys | duplicateKeyCapability | unknownInheritance | duplicateInheritance | crossSystemInheritance
  | duplicateProcessReference | duplicateOSPid | processNotFound | ambiguousProcess
  | duplicateEnvironmentBinding | environmentNotFound | ambiguousEnvironment
  | metadataNotAvailable | unknownMetadataProcess | unknownCapabilityProcess
  | readingNotAvailable | readingNotVisible
  | construction (reason : InformationExposureRuntime.Failure)
  deriving DecidableEq

/-- These are complete explicitly approved host tables. In particular some []
is known empty; none means unknown and is rejected when required. Visibility is independent
of key knowledge, sensitivity and whether a metadata inspection is requested. -/
structure Request where
  occurrence : Nat
  processes : Option (List Process)
  environment : Option (List EnvironmentBinding)
  values : Option (List (Nat × Nat))
  sensitivity : Option (List (Nat × Bool))
  visibility : Option (List (((Nat × Nat) × Kind) × Bool))
  knownKeys : Option (List (Nat × Nat))
  commands : Option (List Command)
  deriving DecidableEq

/-- Redacted events contain no information, carrier, variable name, process
identity or key. The entire ordered event sequence is retained in the audit. -/
inductive Event where
  | initialStorage | environmentAssigned | environmentRemoved | environmentInherited
  | invoked | metadataVisible (kind : Kind) | metadataDenied (kind : Kind)
  | metadataUnavailable (kind : Kind) | metadataOtherSystem (kind : Kind)
  | recovered (kind : Kind)
  | failed (reason : Failure)
  deriving DecidableEq

structure ProcessContext where
  values : List (Nat × Nat)
  sensitivity : List (Nat × Bool)
  visibility : Option (List (((Nat × Nat) × Kind) × Bool))
  knownKeys : Option (List (Nat × Nat))
  deriving DecidableEq

inductive Permission where | allowed | denied | otherSystem deriving DecidableEq

inductive View where
  | unavailable | denied | otherSystem
  | visible (elements : List Element)
  deriving DecidableEq

structure Reading where
  observer : Nat
  process : Nat
  kind : Kind
  view : View
  deriving DecidableEq

structure Recovery where
  reading : Nat
  content : List Nat
  deriving DecidableEq

structure Machine where
  processes : List Process
  environment : List EnvironmentBinding
  invocations : List Invocation
  storage : List Storage
  readings : List Reading
  recoveries : List Recovery
  trace : List Event
  deriving DecidableEq

structure State extends Machine where
  errors : List Failure
  deriving DecidableEq

abbrev Action := EStateM Failure Machine

structure Evaluation where
  context : Option ProcessContext
  state : State
  error : Option Failure
  deriving DecidableEq

structure Summary where
  trace : List Event
  errors : List Failure
  error : Option Failure
  deriving DecidableEq

abbrev Audit := AuditedEvaluation.Audit Summary

abbrev emptyMachine : Machine := ⟨[],[],[],[],[],[],[]⟩

structure Prepared where
  context : ProcessContext
  machine : Machine
  commands : List Command
  deriving DecidableEq

/-- A structural accessor for the existing symbolic information handle. It
neither decodes ciphertext nor grants a process recovery capability. -/
abbrev information := DataProtectionProtocol.Carrier.information

abbrev represent := DataProtectionProtocol.represent

def construct (context : ProcessContext) (expression : Expression) : Except Failure (List Carrier) := do
  let values ← (InformationExposureRuntime.construct context.values expression.content).mapError Failure.construction
  pure (values.map (represent expression.representation))

def process (processes : List Process) (reference : Nat) : Except Failure Process :=
  CheckedInput.lookupUnique .processNotFound .ambiguousProcess reference
    (processes.map fun actual => (actual.reference,actual))

def classify (context : ProcessContext) (carriers : List Carrier) : Except Failure Unit := do
  for carrier in carriers do
    let _ ← CheckedInput.lookupUnique .unknownSensitivity .ambiguousSensitivity
      (information carrier) context.sensitivity

/-- Basic admission validates supplied host tables and actual initial storage.
Unknown visibility/keys remain unknown in ProcessContext; only an operation that needs
these independent observations requires them. No empty-list fallback is added. -/
def prepare (request : Request) : Except Failure Prepared := do
  let processes ← CheckedInput.require .unknownProcesses request.processes
  let environment ← CheckedInput.require .unknownEnvironment request.environment
  let commands ← CheckedInput.require .unknownCommands request.commands
  let values ← CheckedInput.require .unknownValues request.values
  let sensitivity ← CheckedInput.require .unknownSensitivity request.sensitivity
  if !(processes.map Process.reference).Nodup then throw .duplicateProcessReference
  if !(processes.map (fun actual => (actual.operatingSystem,actual.pid))).Nodup then throw .duplicateOSPid
  if !(environment.map (fun binding => (binding.process,binding.name))).Nodup then
    throw .duplicateEnvironmentBinding
  if !(values.map Prod.fst).Nodup then throw (.construction .ambiguousInformation)
  if !(sensitivity.map Prod.fst).Nodup then throw .ambiguousSensitivity
  match request.visibility with
  | none => pure ()
  | some visibility =>
      if !(visibility.map Prod.fst).Nodup then throw .ambiguousVisibility
      for entry in visibility do
        if !(processes.any (fun actual => actual.reference == entry.1.1.1)) then
          throw .unknownMetadataProcess
        if !(processes.any (fun actual => actual.reference == entry.1.1.2)) then
          throw .unknownMetadataProcess
  match request.knownKeys with
  | none => pure ()
  | some knownKeys =>
      if !knownKeys.Nodup then throw .duplicateKeyCapability
      for entry in knownKeys do
        if !(processes.any (fun actual => actual.reference == entry.1)) then
          throw .unknownCapabilityProcess
  let context : ProcessContext := ⟨values,sensitivity,request.visibility,request.knownKeys⟩
  let storage ← environment.mapIdxM fun index binding => do
    let owner ← process processes binding.process
    classify context binding.carriers
    pure (Storage.mk index owner binding.name binding.carriers .initial)
  pure ⟨context,⟨processes,environment,[],storage,[],[],List.replicate storage.length .initialStorage⟩,commands⟩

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

/-- Current environment inspection is distinct from the metadata snapshot of
an invocation. Initial/current environment storage can be viewed even when no
invocation occurs in this execution; it does not manufacture a 214 event. -/
def elements (machine : Machine) (target : Nat) (kind : Kind) : Option (List Element) :=
  match kind with
  | .environment => some ((machine.environment.filter fun binding => binding.process == target).map
      fun binding => ⟨.environment,binding.name,binding.carriers⟩)
  | .argument | .other =>
      ((machine.invocations.reverse.find? fun invocation => invocation.process.reference == target).map
        fun invocation => invocation.elements.filter fun element => element.kind == kind)

/-- A positive zero-capability recovery witness is sufficient for every key
context; it is not an empty-list replacement for unknown metadata. Only a
carrier that cannot be recovered without keys consumes the actual key table. -/
abbrev recoverCarrier := DataProtectionProtocol.recoverCarrier Failure.unknownKeys

def query (context : ProcessContext) (machine : Machine) (observer target : Nat) (kind : Kind) :
    Except Failure View := do
  match ← permission context machine observer target kind with
  | .otherSystem => pure .otherSystem
  | .denied => pure .denied
  | .allowed => match elements machine target kind with
    | none => pure .unavailable
    | some actual => pure (.visible actual)

def emit (event : Event) : Action Unit :=
  modify fun machine => {machine with trace := machine.trace ++ [event]}

def recordStorage (origin : StorageOrigin) (binding : EnvironmentBinding) : Action Unit := do
  let machine ← get
  let owner ← ofExcept (process machine.processes binding.process)
  let storage : Storage := ⟨machine.trace.length,owner,binding.name,binding.carriers,origin⟩
  modify fun machine => {machine with storage := machine.storage ++ [storage]}
  emit (match origin with
    | .initial => .initialStorage | .assigned => .environmentAssigned | .inherited => .environmentInherited)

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

/-- Command effects are real mutations of this closed process table. Payload
construction reuses IER; no second expression or carrier-recovery interpreter
is introduced. Inheritance copies actual parent bindings before recording the
actual invocation metadata. -/
def perform (context : ProcessContext) : Command → Action Unit
  | .setEnvironment target name expression => do
      let machine ← get
      let _ ← ofExcept (process machine.processes target)
      let carriers ← ofExcept (construct context expression)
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

/-- Standard List.forM/EStateM sequencing stops on the first error and retains
the actual machine. No custom fallback, rollback or second runner is added. -/
def run (context : ProcessContext) (commands : List Command) : Action Unit := commands.forM (perform context)

def failure (machine : Machine) (reason : Failure) : State :=
  ⟨{machine with trace := machine.trace ++ [.failed reason]},[reason]⟩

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

end CWE.ProcessInformationRuntime
