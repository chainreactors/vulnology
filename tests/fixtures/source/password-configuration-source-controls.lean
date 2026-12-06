/-! A model consumes an actual successful check in the exact complete or
partial evaluation. Historical snapshots remain immutable. Unrelated semantic
predicates are parameters rather than false/empty replacements for unknown
metadata. Physical observation/modification uses the same concrete primitives. -/
namespace CWE.StorageMediumRuntime

structure Admitted (request : Request) (focus : Focus) where
  state : State
  evaluated : (evaluate request).state = .ok state
  checked : Checked
  member : checked ∈ state.checks
  stored : checked.storage ∈ state.storage
  focused : checked.focus = focus

/-- Extract a checked record through bounds and actual execution evidence.
There is no partial indexing or default record when execution was rejected. -/
def Admitted.ofIndices (request : Request) (focus : Focus) (state : State)
    (evaluated : (evaluate request).state = .ok state)
    (checkIndex : Fin state.checks.length) (storageIndex : Fin state.storage.length)
    (recorded : state.checks[checkIndex.val].storage = state.storage[storageIndex.val])
    (focused : state.checks[checkIndex.val].focus = focus) : Admitted request focus where
  state := state
  evaluated := evaluated
  checked := state.checks[checkIndex.val]
  member := List.getElem_mem checkIndex.isLt
  stored := recorded.symm ▸ List.getElem_mem storageIndex.isLt
  focused := focused

abbrev Admitted.storage {request focus} (actual : Admitted request focus) := actual.checked.storage

def handling {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) : DataHandling Unit Nat Carrier Resource Unit :=
  handlingAtStorage actual.storage
    (fun _ => actual.checked ∈ actual.state.checks ∧ actual.storage ∈ actual.state.storage)
    (fun _ => actual.storage ∈ actual.state.storage) (fun _ => true) sensitive critical

def classified (context : Context) (value : Nat) : Prop := sensitivity context value = .ok true

def passwordModel {request} (actual : Admitted request .password)
    (sensitive critical : Nat → Prop) : StoredPasswords Unit Nat Carrier Resource Unit where
  handling := handling actual sensitive critical
  password := fun value => ∃ settings,
    validatePasswords request.context actual.storage.snapshot = .ok settings ∧
    ∃ setting ∈ settings, setting.current = value

abbrev Role := Unit → Resource → Prop
structure MediaRoles where
  file : Role
  disk : Role
  registry : Role
  memory : Role
  gui : Role
  executable : Role

/-- Only the checked medium is supplied by this interpretation. The five
unrelated media remain arbitrary. Consequently this selection does not imply
that file/executable or memory/GUI roles are disjoint. -/
def mediaModel {request focus} (actual : Admitted request focus)
    (other : MediaRoles) (critical : Nat → Prop) : StorageMedia Unit Nat Carrier Resource Unit where
  handling := handling actual (classified request.context) critical
  file := if focus = .file then fun _ resource => resource = actual.storage.resource ∧
    ∃ node, actual.storage.resource.key = .file node else other.file
  disk := other.disk
  registry := if focus = .registry then fun _ resource => resource = actual.storage.resource ∧
    registryRole request.context actual.storage = .ok () else other.registry
  memory := if focus = .memory then fun _ resource => resource = actual.storage.resource ∧
    ∃ address lifetime, actual.storage.resource.key = .memory address lifetime else other.memory
  gui := if focus = .gui then fun _ resource => resource = actual.storage.resource ∧
    widgetRole request.context actual.storage = .ok () else other.gui
  executable := if focus = .executable then fun _ resource => resource = actual.storage.resource ∧
    ∃ image, actual.checked.image = some image ∧ image.resource = resource else other.executable

structure NativeAdmitted (request : Request) extends Admitted request .nativeACL where
  mechanism : Mechanism
  native : checked.native = some mechanism

def nativeModel {request} (actual : NativeAdmitted request) (critical : Nat → Prop) :
    StorageMechanisms Unit Nat Carrier Resource Unit Mechanism where
  handling := handling actual.toAdmitted (classified request.context) critical
  mechanism := fun _ => actual.mechanism
  fileSystemOrDevice := fun mechanism => mechanism.kind = .filesystem ∨ mechanism.kind = .device
  builtInAccessControl := Mechanism.builtInAccessControl

def physicallyReadable (context : Context) (storage : Storage) : Prop :=
  ∃ actual raw after,
    rawRead context storage.site (machineAt storage.snapshot) = .ok (actual,raw) after ∧
    actual.key = storage.resource.key ∧ storage.handle ∈ actual.handles

def overwriteSnapshot (context : Context) (storage : Storage) : Except Failure World := do
  let actual ← locate context storage.snapshot storage.site
  let carriers ← actual.handles.mapM fun handle =>
    (StorageMediumOperations.decode storage.codec handle).mapError Failure.operation
  writeSite context storage.snapshot storage.site carriers

def effectivelyModifiable (context : Context) (storage : Storage) (actor : Nat) : Prop :=
  (capability context actor storage.resource.key .write = .ok true ∧
    ∃ after, overwriteSnapshot context storage = .ok after) ∨
  (capability context actor storage.resource.key .erase = .ok true ∧
    ∃ after, removeSite context storage.snapshot storage.site = .ok after)

def accessModel {request} (actual : Admitted request .access) (critical : Nat → Prop) :
    StorageAccessControl Unit Nat Carrier Resource Unit Nat where
  disclosure := {
    handling := handling actual (classified request.context) critical
    authorized := fun actor value => readPolicy request.context actor value = .ok true
    canObserve := fun actor location carrier =>
      location = .stored actual.storage.resource ∧ carrier = actual.storage.carrier ∧
      capability request.context actor actual.storage.resource.key .read = .ok true ∧
      physicallyReadable request.context actual.storage
    canRecover := fun actor carrier value => recoverCarrier request.context.knownKeys actor carrier = .ok (some value) }
  authorizedWrite := fun actor resource => writePolicy request.context actor resource.key = .ok true
  canWriteOrErase := fun actor resource => resource = actual.storage.resource ∧
    effectivelyModifiable request.context actual.storage actor

end CWE.StorageMediumRuntime

namespace CWE.StorageMediumRuntime

theorem handling_present_iff {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) (carrier : Carrier) (location : DataLocation Resource Unit) :
    (handling actual sensitive critical).Present () carrier location ↔
      carrier = actual.storage.carrier ∧ location = .stored actual.storage.resource := by
  constructor
  · intro present
    have equality : some (actual.storage.carrier,DataLocation.stored actual.storage.resource) =
        some (carrier,location) := present.2.2.1
    have pairEquality := Option.some.inj equality
    exact ⟨(congrArg Prod.fst pairEquality).symm,(congrArg Prod.snd pairEquality).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨actual.member,actual.stored⟩,actual.stored,rfl,
      DataProtectionProtocol.carries_information actual.storage.carrier⟩

theorem storedCleartext_iff {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) (resource : Resource) :
    (handling actual sensitive critical).StoredCleartext () resource ↔
      resource = actual.storage.resource ∧ DataProtectionProtocol.cleartext actual.storage.carrier := by
  constructor
  · rintro ⟨carrier,present,clear⟩
    obtain ⟨carrierEquality,resourceEquality⟩ := (handling_present_iff actual sensitive critical carrier (.stored resource)).mp present
    cases carrierEquality
    exact ⟨DataLocation.stored.inj resourceEquality,clear.2⟩
  · rintro ⟨rfl,clear⟩
    exact ⟨actual.storage.carrier,(handling_present_iff actual sensitive critical _ _).mpr ⟨rfl,rfl⟩,
      DataProtectionProtocol.carries_information _,clear⟩

theorem password_storage_iff {request} (actual : Admitted request .password)
    (sensitive critical : Nat → Prop) :
    PlaintextPasswordStorage (passwordModel actual sensitive critical) () ↔
      (∃ settings, validatePasswords request.context actual.storage.snapshot = .ok settings ∧
        ∃ setting ∈ settings, setting.current = actual.storage.carrier.information) ∧
      DataProtectionProtocol.cleartext actual.storage.carrier := by
  constructor
  · rintro ⟨password,resource,stored⟩
    exact ⟨password,((storedCleartext_iff actual sensitive critical resource).mp stored).2⟩
  · rintro ⟨password,clear⟩
    exact ⟨password,actual.storage.resource,
      (storedCleartext_iff actual sensitive critical _).mpr ⟨rfl,clear⟩⟩

/-- Concrete authorization negation is justified only by a known decision.
This lemma cannot turn unavailable or ambiguous metadata into an unauthorised
actor. The successful access check supplies those applicable decisions. -/
theorem known_decision_not_true_iff_false (decision : Except Failure Bool)
    (known : ∃ value, decision = .ok value) :
    (¬ decision = .ok true) ↔ decision = .ok false := by
  obtain ⟨value,rfl⟩ := known
  cases value <;> simp

theorem explicit_read_denial_is_unauthorized {request} (actual : Admitted request .access)
    (critical : Nat → Prop) (actor value : Nat)
    (denied : readPolicy request.context actor value = .ok false) :
    ¬ (accessModel actual critical).disclosure.authorized actor value := by
  change ¬ readPolicy request.context actor value = .ok true
  rw [denied]
  simp

theorem explicit_write_denial_is_unauthorized {request} (actual : Admitted request .access)
    (critical : Nat → Prop) (actor : Nat) (resource : Resource)
    (denied : writePolicy request.context actor resource.key = .ok false) :
    ¬ (accessModel actual critical).authorizedWrite actor resource := by
  change ¬ writePolicy request.context actor resource.key = .ok true
  rw [denied]
  simp

theorem sealed_carrier_excludes_all_cleartext_media {request focus}
    (actual : Admitted request focus) (other : MediaRoles) (critical : Nat → Prop)
    (key value : Nat) (sealed : actual.storage.carrier = .idealSealed key value)
    (role : Role) :
    ¬ CleartextSensitiveStorageAt (mediaModel actual other critical) role () := by
  rintro ⟨_,resource,stored,_⟩
  have clear := ((storedCleartext_iff actual (classified request.context) critical resource).mp stored).2
  rw [sealed] at clear
  exact clear

theorem unauthorized_erase_establishes_insecure_storage {request}
    (actual : Admitted request .access) (critical : Nat → Prop) (actor : Nat)
    (sensitive : classified request.context actual.storage.carrier.information)
    (denied : writePolicy request.context actor actual.storage.resource.key = .ok false)
    (allowed : capability request.context actor actual.storage.resource.key .erase = .ok true)
    (possible : ∃ after, removeSite request.context actual.storage.snapshot actual.storage.site = .ok after) :
    InsecureSensitiveStorage (accessModel actual critical) () := by
  refine ⟨actual.storage.carrier,actual.storage.resource,?_,sensitive,Or.inr ?_⟩
  · exact (handling_present_iff actual (classified request.context) critical _ _).mpr ⟨rfl,rfl⟩
  · exact ⟨actor,explicit_write_denial_is_unauthorized actual critical _ _ denied,
      rfl,Or.inr ⟨allowed,possible⟩⟩

/-- Confidentiality requires the same actual storage, an explicitly denied
intended read, physical observation and successful carrier recovery. -/
theorem unauthorized_recovery_establishes_insecure_storage {request}
    (actual : Admitted request .access) (critical : Nat → Prop) (actor : Nat)
    (sensitive : classified request.context actual.storage.carrier.information)
    (denied : readPolicy request.context actor actual.storage.carrier.information = .ok false)
    (allowed : capability request.context actor actual.storage.resource.key .read = .ok true)
    (readable : physicallyReadable request.context actual.storage)
    (recovered : recoverCarrier request.context.knownKeys actor actual.storage.carrier =
      .ok (some actual.storage.carrier.information)) :
    InsecureSensitiveStorage (accessModel actual critical) () := by
  refine ⟨actual.storage.carrier,actual.storage.resource,?_,sensitive,Or.inl ?_⟩
  · exact (handling_present_iff actual (classified request.context) critical _ _).mpr ⟨rfl,rfl⟩
  · exact ⟨actor,explicit_read_denial_is_unauthorized actual critical _ _ denied,
      ⟨rfl,rfl,allowed,readable⟩,recovered⟩


theorem all_denied_capabilities_cannot_grant_access (context : Context)
    (entries : List ((Nat × Key × Access) × Bool))
    (table : context.capabilities = some entries)
    (denied : ∀ entry ∈ entries, entry.2 = false)
    (observer : Nat) (key : Key) (access : Access) :
    capability context observer key access ≠ .ok true := by
  intro successful
  cases admitted : actor context observer with
  | error reason =>
      simp only [capability,admitted] at successful
      change (Except.error reason : Except Failure Bool) = .ok true at successful
      contradiction
  | ok value =>
      have lookup : CheckedInput.lookupUnique Failure.unknownCapability Failure.ambiguousCapability
          (observer,key,access) entries = .ok true := by
        simpa [capability,admitted,table,CheckedInput.require] using successful
      have impossible : true = false := CheckedInput.lookupUnique_preserves_values denied lookup
      contradiction

/-- Compositional execution equations keep concrete verification at command
boundaries. They are standard List.forM/EStateM equations, not another runner. -/
theorem runIndexed_nil (context : Context) (machine : Machine) :
    runIndexed context [] machine = .ok () machine := rfl

theorem runIndexed_success (context : Context) (command : Command) (index : Nat)
    (rest : List (Command × Nat)) (before middle : Machine)
    (result : EStateM.Result Failure Machine Unit)
    (step : framed (.command index) (.command command) (perform context command) before = .ok () middle)
    (tail : runIndexed context rest middle = result) :
    runIndexed context ((command,index) :: rest) before = result := by
  change EStateM.seqRight (framed (.command index) (.command command) (perform context command))
    (fun _ => runIndexed context rest) before = result
  simp only [EStateM.seqRight,step,tail]

theorem runIndexed_failure (context : Context) (command : Command) (index : Nat)
    (rest : List (Command × Nat)) (before retained : Machine) (reason : Failure)
    (step : framed (.command index) (.command command) (perform context command) before = .error reason retained) :
    runIndexed context ((command,index) :: rest) before = .error reason retained := by
  change EStateM.seqRight (framed (.command index) (.command command) (perform context command))
    (fun _ => runIndexed context rest) before = .error reason retained
  simp only [EStateM.seqRight,step]

theorem evaluate_prepared_execution (request : Request) (prepared : Prepared)
    (result : EStateM.Result Failure Machine Unit)
    (preparation : prepare request = .ok prepared)
    (execution : EStateM.bind
      (initializeStorage request.context prepared.allocations)
      (fun _ : Unit => run request.context request.commands) prepared.machine = result) :
    evaluate request = finishEvaluation request prepared.allocations result := by
  unfold evaluate
  rw [preparation]
  exact congrArg (finishEvaluation request prepared.allocations) execution

theorem first_error_keeps_partial_machine (first : Action Unit) (continuation : Unit → Action Unit)
    (machine retained : Machine) (reason : Failure)
    (actual : first machine = .error reason retained) :
    EStateM.bind first continuation machine = .error reason retained := by
  simp only [EStateM.bind,actual]

theorem failure_frame_keeps_original_operation_and_partial_effects
    (position : Position) (operation : Operation) (action : Action Unit)
    (machine retained : Machine) (reason : Failure)
    (actual : action {machine with
      frames := machine.frames ++ [⟨position,operation,.started⟩]
      trace := machine.trace ++ [.started position]} = .error reason retained) :
    framed position operation action machine = .error reason {retained with
      frames := retained.frames ++ [⟨position,operation,.failed reason⟩]
      failureAt := some position} := by
  simp only [framed,actual]

theorem evaluation_retains_entire_original_request (request : Request) :
    (evaluate request).input = request := by
  unfold evaluate
  split
  · rfl
  · unfold finishEvaluation
    split <;> rfl

theorem audit_preserves_entire_redacted_history (operation : Request → Evaluation)
    (request : Request) (history : List Audit) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.StorageMediumRuntime

namespace SourcePasswordConfiguration

open CWE.PasswordConfigurationRuntime

/-- The complete source wrapper delegates the execution to the original target
once and appends one redacted result. All failures and partial effects remain in
the complete result used by the universal refinement obligation. -/
def perform (request : Request) (history : List Audit) : Evaluation request × List Audit :=
  let runtime := CWE.StorageMediumRuntime.evaluate request.original
  let result : Evaluation request := ⟨runtime,inspectRaw request runtime⟩
  CWE.AuditedEvaluation.record summarize request.original.occurrence result history

def bytes {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure PasswordValue × List ViewAudit :=
  projectView (fun (view : ByteObservation actual) => view.raw.value) (observeBytes actual history)

def frameworks {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure FrameworkRoles × List ViewAudit :=
  projectView (fun (view : FrameworkObservation actual) => view.roles) (observeFrameworks actual history)

def readers {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (List (Nat × Bool)) × List ViewAudit :=
  projectView (fun (view : ReaderObservation actual) => view.readers.map fun reader => (reader.actor,reader.knowsBefore)) (observeReaders actual history)

end SourcePasswordConfiguration

/-! Small original programs, not copied evaluator states. The first program
reads a password already present in an external-service configuration file;
it neither registers a local account nor runs setPassword/check commands. -/
namespace CWE.PasswordConfigurationRuntimeExamples

open PasswordConfigurationRuntime

def context : StorageMediumRuntime.Context := {
  codec := ⟨[(700,.clear 7),(900,.idealSealed 50 7),(0,.clear 0)]⟩
  routes := [([],.direct),([10],.direct)]
  writable := []
  heapEnvironment := ⟨none,none⟩
  sensitivity := none
  mechanisms := none
  actors := none
  capabilities := none
  intendedRead := none
  intendedWrite := none
  knownKeys := none
  imageBudget := none }

def existing : Request := {
  original := {
    occurrence := 700
    context := context
    store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [700]⟩]
    filePaths := some [(1,[10])]
    allocations := some []
    registries := none
    widgets := none
    passwords := none
    commands := [] }
  storage := 0
  field := ⟨700,0,1,[10],40,0⟩
  fields := some [⟨⟨700,0,1,[10],40,0⟩,some true,some true,.present 7,none,none⟩]
  values := none }

/-! Test-only original executions and explicit admitted fixture data. Runtime
equations cover the entire result; metadata remains separate from execution. -/
namespace Fixture
open StorageMediumRuntime

abbrev Actors := Option (List Nat)
abbrev Capabilities := Option (List ((Nat × Key × Access) × Bool))
abbrev Knowledge := Option (List (Nat × Bool))

def directory : FileInformationRuntime.Node := ⟨0,none,0,.directory⟩
def file (handle : Nat) : FileInformationRuntime.Node := ⟨1,some 0,10,.data [handle]⟩
def world (handle : Nat) : World := {
  version := 0
  store := [directory,file handle]
  filePaths := [(1,[10])]
  heap := TypedResourceProtocol.initial
  registries := existing.original.registries
  widgets := existing.original.widgets
  passwords := existing.original.passwords }
def prepared (handle : Nat) : Prepared := ⟨machineAt (world handle),[]⟩
def capture (handle : Nat) (carrier : Carrier) : Storage :=
  ⟨world handle,context.codec,.file [10],⟨0,.file 1⟩,handle,carrier⟩
def initial (handle : Nat) (carrier : Carrier) : Machine := {(prepared handle).machine with
  storage := [capture handle carrier]
  trace := [.started .initialStorage,.initialStorage,.completed .initialStorage]
  frames := [⟨.initialStorage,.initialStorage,.started⟩,
    ⟨.initialStorage,.initialStorage,.completed⟩] }
def stored (before : Machine) (world : World) (capture : Storage) (command : Command) : Machine := {before with
  world := world
  storage := before.storage ++ [capture]
  trace := before.trace ++ [.started (.command 0),.stored,.completed (.command 0)]
  frames := before.frames ++ [⟨.command 0,.command command,.started⟩,
    ⟨.command 0,.command command,.completed⟩] }
def checkFailed (before : Machine) (capture : Storage) (index : Nat) : Machine := {before with
  storage := before.storage ++ [capture]
  trace := before.trace ++ [.started (.command index)]
  frames := before.frames ++ [⟨.command index,.command (.check .file (.file [10])),.started⟩,
    ⟨.command index,.command (.check .file (.file [10])),.failed .unknownSensitivity⟩]
  failureAt := some (.command index) }
def source (handle : Nat) (actors : Actors) (capabilities : Capabilities) : StorageMediumRuntime.Request :=
  {existing.original with
    context := {context with actors := actors,capabilities := capabilities}
    store := some [directory,file handle]}
def finished (request : StorageMediumRuntime.Request) (handle : Nat) (carrier : Carrier) :
    StorageMediumRuntime.Evaluation :=
  finishEvaluation request [] (.ok () (initial handle carrier))

theorem after_initialize (request : StorageMediumRuntime.Request) (prepared : Prepared)
    (initial : Machine) (result : EStateM.Result StorageMediumRuntime.Failure Machine Unit)
    (preparation : prepare request = .ok prepared)
    (captured : initializeStorage request.context prepared.allocations prepared.machine = .ok () initial)
    (commands : run request.context request.commands initial = result) :
    StorageMediumRuntime.evaluate request = finishEvaluation request prepared.allocations result := by
  apply evaluate_prepared_execution _ _ _ preparation
  unfold EStateM.bind
  rw [captured]
  exact commands

theorem empty_execution (request : StorageMediumRuntime.Request) (handle : Nat) (carrier : Carrier)
    (preparation : prepare request = .ok (prepared handle))
    (captured : initializeStorage request.context [] (prepared handle).machine =
      .ok () (initial handle carrier))
    (commands : request.commands = []) :
    StorageMediumRuntime.evaluate request = finished request handle carrier := by
  apply after_initialize _ (prepared handle) _ _ preparation captured
  rw [commands]
  exact runIndexed_nil _ _

theorem clear_evaluate (actors : Actors) (capabilities : Capabilities) :
    StorageMediumRuntime.evaluate (source 700 actors capabilities) =
      finished (source 700 actors capabilities) 700 (.clear 7) :=
  empty_execution _ _ _ rfl rfl rfl

def request (handle : Nat) (carrier : Carrier) (actors : Actors) (capabilities : Capabilities)
    (frameworks : Option FrameworkRoles) (knowledge : Knowledge) (values : Option (List ValueEntry)) :
    PasswordConfigurationRuntime.Request := {
  original := source handle actors capabilities
  storage := 0
  field := existing.field
  fields := some [⟨existing.field,some true,some true,.present carrier.information,frameworks,knowledge⟩]
  values := values }

def observation (request : PasswordConfigurationRuntime.Request) {evaluation : StorageMediumRuntime.Evaluation}
    (state : StorageMediumRuntime.State) (storage : Storage)
    (member : storage ∈ state.storage) (frameworks : Option FrameworkRoles) (knowledge : Knowledge)
    (evaluated : evaluation.state = .ok state) : PasswordObservation request evaluation where
  state := state
  evaluated := evaluated
  storage := storage
  member := member
  field := ⟨request.field,some true,some true,.present storage.carrier.information,frameworks,knowledge⟩
  selected := rfl
  configurationKnown := rfl
  passwordKnown := rfl
  identity := storage.carrier.information
  fieldIdentity := rfl
  carried := DataProtectionProtocol.carries_information _

def first (request : PasswordConfigurationRuntime.Request) {evaluation : StorageMediumRuntime.Evaluation}
    (handle : Nat) (carrier : Carrier)
    (frameworks : Option FrameworkRoles) (knowledge : Knowledge)
    (evaluated : evaluation.state = .ok ⟨initial handle carrier,[]⟩) : PasswordObservation request evaluation :=
  observation request ⟨initial handle carrier,[]⟩ (capture handle carrier)
    List.mem_cons_self frameworks knowledge evaluated

/-- Transport only acceptance; the fixture observation keeps its explicit data. -/
theorem inspected_execution (request : PasswordConfigurationRuntime.Request)
    (runtime completed : StorageMediumRuntime.Evaluation)
    (state : StorageMediumRuntime.State) (storage : Storage)
    (member : storage ∈ state.storage) (frameworks : Option FrameworkRoles) (knowledge : Knowledge)
    (evaluated : completed.state = .ok state) (executed : runtime = completed)
    (inspected : inspectRaw request completed =
      .ok (.configured (observation request state storage member frameworks knowledge evaluated))) :
    inspectRaw request runtime = .ok (.configured
      (observation request state storage member frameworks knowledge (by rw [executed]; exact evaluated))) := by
  subst runtime
  exact inspected

def admitted (request : PasswordConfigurationRuntime.Request) (handle : Nat) (carrier : Carrier)
    (frameworks : Option FrameworkRoles) (knowledge : Knowledge)
    (executed : StorageMediumRuntime.evaluate request.original = finished request.original handle carrier)
    (inspected : inspectRaw request (finished request.original handle carrier) =
      .ok (.configured (first request handle carrier frameworks knowledge rfl))) :
    PasswordConfigurationRuntime.Admitted request (PasswordConfigurationRuntime.evaluate request) where
  canonical := rfl
  actual := first request handle carrier frameworks knowledge (by
    dsimp only [PasswordConfigurationRuntime.evaluate]
    rw [executed]
    rfl)
  accepted := by
    dsimp only [PasswordConfigurationRuntime.evaluate]
    exact inspected_execution request _ (finished request.original handle carrier)
      ⟨initial handle carrier,[]⟩ (capture handle carrier) List.mem_cons_self
      frameworks knowledge rfl executed inspected

def admittedClear (actors : Actors) (capabilities : Capabilities) (frameworks : Option FrameworkRoles)
    (knowledge : Knowledge) (values : Option (List ValueEntry)) :=
  admitted (request 700 (.clear 7) actors capabilities frameworks knowledge values) 700 (.clear 7)
    frameworks knowledge (clear_evaluate actors capabilities) rfl

def admittedZero :=
  admitted (request 0 (.clear 0) none none none none (some [⟨⟨0,[65]⟩,some .rawOctets⟩]))
    0 (.clear 0) none none (empty_execution _ _ _ rfl rfl rfl) rfl

def admittedSealed :=
  admitted (request 900 (.idealSealed 50 7) (some [3]) (some [((3,.file 1,.read),true)])
    (some ⟨true,false⟩) (some [(3,false)]) none) 900 (.idealSealed 50 7)
    (some ⟨true,false⟩) (some [(3,false)])
    (empty_execution _ _ _ rfl rfl rfl) rfl

theorem bytes_known {request evaluation} {actual : PasswordConfigurationRuntime.Admitted request evaluation} (view : ByteObservation actual) :
    inspectBytes actual = .ok view := by
  cases view with
  | mk value known =>
    unfold inspectBytes
    split <;> rename_i inspected
    all_goals cases inspected.symm.trans known <;> rfl
theorem frameworks_known {request evaluation} {actual : PasswordConfigurationRuntime.Admitted request evaluation} (view : FrameworkObservation actual) :
    inspectFrameworks actual = .ok view := by
  cases view with
  | mk value known =>
    unfold inspectFrameworks
    split <;> rename_i inspected
    all_goals cases inspected.symm.trans known <;> rfl
theorem readers_known {request evaluation} {actual : PasswordConfigurationRuntime.Admitted request evaluation} (view : ReaderObservation actual) :
    inspectReaders actual = .ok view := by
  cases view with
  | mk value known =>
    unfold inspectReaders
    split <;> rename_i inspected
    all_goals cases inspected.symm.trans known <;> rfl

end Fixture

def existingActual : Admitted existing (evaluate existing) := 
  Fixture.admittedClear none none none none none

theorem existing_file_needs_no_accounts_checks_sensitivity_or_bytes :
    existing.original.passwords = none ∧ existing.original.commands = [] ∧
    existing.original.context.sensitivity = none ∧ existing.values = none ∧
    existingActual.value = 7 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem legitimate_binding_really_completes : BindingComplete (evaluate existing) :=
  ⟨rfl,rfl,.configured existingActual.actual,existingActual.accepted⟩

theorem unknown_metadata_is_three_independent_errors :
    inspectBytes existingActual = .error .unknownValues ∧
    inspectFrameworks existingActual = .error .unknownFramework ∧
    inspectReaders existingActual = .error .unknownActors := ⟨rfl,rfl,rfl⟩

def aspNet : Request := {existing with fields := some [
  ⟨existing.field,some true,some true,.present 7,some ⟨true,false⟩,none⟩]}
def aspNetActual : Admitted aspNet (evaluate aspNet) := 
  Fixture.admittedClear none none (some ⟨true,false⟩) none none

def aspNetView : FrameworkObservation aspNetActual := ⟨⟨true,false⟩,rfl⟩

theorem aspnet_roles_known_while_bytes_and_readers_unknown :
    ((inspectFrameworks aspNetActual).toOption.map fun view => view.roles) = some ⟨true,false⟩ ∧
    inspectBytes aspNetActual = .error .unknownValues ∧
    inspectReaders aspNetActual = .error .unknownActors := by
  rw [Fixture.frameworks_known aspNetView]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_aspnet_plaintext_has_cwe13_without_byte_or_reader_metadata (sensitive critical : Nat → Prop) :
    AspNetPlaintextPasswordInConfiguration (configuration aspNetActual sensitive critical)
      (frameworkModel aspNetActual aspNetView) 700 :=
  (aspnet_classification_iff aspNetActual aspNetView sensitive critical).mpr ⟨True.intro,rfl⟩

def empty : Request := {existing with values := some [⟨⟨7,[]⟩,some .rawOctets⟩]}
def emptyActual : Admitted empty (evaluate empty) := 
  Fixture.admittedClear none none none none (some [⟨⟨7,[]⟩,some .rawOctets⟩])

def emptyBytes : ByteObservation emptyActual := ⟨⟨⟨7,[]⟩,rfl,rfl⟩,rfl⟩

theorem explicit_empty_is_available_without_platform_or_reader_metadata :
    ((inspectBytes emptyActual).toOption.map fun view => view.raw.value.bytes) = some [] ∧
    inspectFrameworks emptyActual = .error .unknownFramework ∧
    inspectReaders emptyActual = .error .unknownActors := by
  rw [Fixture.bytes_known emptyBytes]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_empty_at_nonzero_identity_has_cwe258 (sensitive critical : Nat → Prop) :
    EmptyPasswordInConfigurationFile (byteConfiguration emptyActual emptyBytes sensitive critical) byteValues 700 :=
  (empty_configuration_classification_iff emptyActual emptyBytes sensitive critical).mpr rfl

def zeroNonempty : Request := {existing with
  original := {existing.original with store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [0]⟩]}
  fields := some [⟨existing.field,some true,some true,.present 0,none,none⟩]
  values := some [⟨⟨0,[65]⟩,some .rawOctets⟩]}
def zeroNonemptyActual : Admitted zeroNonempty (evaluate zeroNonempty) := 
  Fixture.admittedZero

def zeroNonemptyBytes : ByteObservation zeroNonemptyActual := ⟨⟨⟨0,[65]⟩,rfl,rfl⟩,rfl⟩

theorem actual_zero_identity_is_not_empty (sensitive critical : Nat → Prop) :
    ¬ EmptyPasswordInConfigurationFile (byteConfiguration zeroNonemptyActual zeroNonemptyBytes sensitive critical) byteValues 700 := by
  intro empty
  have impossible := (empty_configuration_classification_iff zeroNonemptyActual zeroNonemptyBytes sensitive critical).mp empty
  cases impossible

def noPotentialReader : Request := {existing with original := {existing.original with context := {context with
  actors := some [3]
  capabilities := some [((3,.file 1,.read),false)]}}}
def noPotentialReaderActual : Admitted noPotentialReader (evaluate noPotentialReader) := 
  Fixture.admittedClear (some [3]) (some [((3,.file 1,.read),false)]) none none none

theorem denied_actor_does_not_require_prior_knowledge :
    ((inspectReaders noPotentialReaderActual).toOption.map fun view => view.readers.length) = some 0 ∧
    noPotentialReaderActual.field.priorKnowledge = none := ⟨rfl,rfl⟩

def potentialReader : Request := {existing with original := {existing.original with context := {context with
  actors := some [3]
  capabilities := some [((3,.file 1,.read),true)]}}}
def potentialReaderActual : Admitted potentialReader (evaluate potentialReader) := 
  Fixture.admittedClear (some [3]) (some [((3,.file 1,.read),true)]) none none none

theorem possible_reader_requires_known_prior_knowledge :
    inspectReaders potentialReaderActual = .error .unknownKnowledge := rfl

def ignorantReader : Request := {potentialReader with fields := some [
  ⟨existing.field,some true,some true,.present 7,none,some [(3,false)]⟩]}
def ignorantReaderActual : Admitted ignorantReader (evaluate ignorantReader) := 
  Fixture.admittedClear (some [3]) (some [((3,.file 1,.read),true)]) none (some [(3,false)]) none

def ignorantReaderView : ReaderObservation ignorantReaderActual where
  readers := [{
    actor := 3
    knowsBefore := false
    domain := [3]
    domainKnown := rfl
    member := by decide
    allowed := rfl
    knowledge := [(3,false)]
    knowledgeKnown := rfl
    known := rfl
    reading := ⟨⟨.file [10],.file 1,[700]⟩,.file ⟨[10],.data [700],[700]⟩,
      StorageMediumRuntime.machineAt (Fixture.world 700),rfl,rfl,by decide⟩ }]
  known := rfl

theorem potential_ignorant_reader_is_retained_without_byte_or_framework_metadata :
    ((inspectReaders ignorantReaderActual).toOption.map fun view => view.readers.map fun row => (row.actor,row.knowsBefore)) =
      some [(3,false)] ∧ inspectBytes ignorantReaderActual = .error .unknownValues ∧
      inspectFrameworks ignorantReaderActual = .error .unknownFramework := by
  rw [Fixture.readers_known ignorantReaderView]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_ignorant_possible_reader_has_cwe260 (sensitive critical : Nat → Prop) :
    PasswordInConfigurationFile (configuration ignorantReaderActual sensitive critical)
      (exposureModel ignorantReaderActual ignorantReaderView) 700 :=
  (potential_reader_classification_iff ignorantReaderActual ignorantReaderView sensitive critical).mpr ⟨⟨0,by decide⟩,rfl⟩

def sealed : Request := {ignorantReader with
  original := {ignorantReader.original with store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [900]⟩]}
  fields := some [⟨existing.field,some true,some true,.present 7,some ⟨true,false⟩,some [(3,false)]⟩]}
def sealedActual : Admitted sealed (evaluate sealed) := 
  Fixture.admittedSealed

def sealedFrameworks : FrameworkObservation sealedActual := ⟨⟨true,false⟩,rfl⟩
def sealedReaders : ReaderObservation sealedActual where
  readers := [{
    actor := 3
    knowsBefore := false
    domain := [3]
    domainKnown := rfl
    member := by decide
    allowed := rfl
    knowledge := [(3,false)]
    knowledgeKnown := rfl
    known := rfl
    reading := ⟨⟨.file [10],.file 1,[900]⟩,.file ⟨[10],.data [900],[900]⟩,
      StorageMediumRuntime.machineAt (Fixture.world 900),rfl,rfl,by decide⟩ }]
  known := rfl

theorem sealed_configuration_is_260_without_plaintext_variant_or_keys (sensitive critical : Nat → Prop) :
    PasswordInConfigurationFile (configuration sealedActual sensitive critical) (exposureModel sealedActual sealedReaders) 700 ∧
    ¬ AspNetPlaintextPasswordInConfiguration (configuration sealedActual sensitive critical)
      (frameworkModel sealedActual sealedFrameworks) 700 ∧ sealed.original.context.knownKeys = none := by
  refine ⟨(potential_reader_classification_iff sealedActual sealedReaders sensitive critical).mpr ⟨⟨0,by decide⟩,rfl⟩,?_,rfl⟩
  intro plaintext
  exact ((aspnet_classification_iff sealedActual sealedFrameworks sensitive critical).mp plaintext).1

def nonconfiguration : Request := {existing with fields := some [
  ⟨existing.field,some false,none,.externalReference,none,none⟩]}

theorem known_nonconfiguration_completes_without_password_metadata :
    (summarize (evaluate nonconfiguration)).observation = .notConfiguration ∧
    (evaluate nonconfiguration).runtime.error = none ∧
    (evaluate nonconfiguration).runtime.continuation = .complete := ⟨rfl,rfl,rfl⟩

def nonpassword : Request := {existing with fields := some [
  ⟨existing.field,some true,some false,.externalReference,none,none⟩]}

theorem known_nonpassword_completes_without_value_metadata :
    (summarize (evaluate nonpassword)).observation = .notPassword ∧
    (evaluate nonpassword).runtime.error = none ∧
    (evaluate nonpassword).runtime.continuation = .complete := ⟨rfl,rfl,rfl⟩

def unknownEncoding : Request := {empty with values := some [⟨⟨7,[]⟩,none⟩]}
def unknownEncodingActual : Admitted unknownEncoding (evaluate unknownEncoding) := 
  Fixture.admittedClear none none none none (some [⟨⟨7,[]⟩,none⟩])

theorem absent_encoding_is_not_empty_bytes :
    inspectBytes unknownEncodingActual = .error .unknownEncoding := rfl

def invalidOctet : Request := {empty with values := some [⟨⟨7,[256]⟩,some .rawOctets⟩]}
def invalidOctetActual : Admitted invalidOctet (evaluate invalidOctet) := 
  Fixture.admittedClear none none none none (some [⟨⟨7,[256]⟩,some .rawOctets⟩])

theorem arbitrary_naturals_are_not_validated_raw_octets :
    inspectBytes invalidOctetActual = .error .invalidOctet := rfl

def unsupportedEncoding : Request := {empty with values := some [⟨⟨7,[]⟩,some (.codeUnits 16)⟩]}
def unsupportedEncodingActual : Admitted unsupportedEncoding (evaluate unsupportedEncoding) := 
  Fixture.admittedClear none none none none (some [⟨⟨7,[]⟩,some (.codeUnits 16)⟩])

theorem unsupported_codec_has_no_raw_octet_fallback :
    inspectBytes unsupportedEncodingActual = .error .unsupportedEncoding := rfl

def partialRequest : Request := {existing with original := {existing.original with
  commands := [.check .file (.file [10]),.remove (.file [10])]}}
namespace Fixture
open StorageMediumRuntime

def partialCommand : Command := .check .file (.file [10])
def partialStopped : Machine := checkFailed (initial 700 (.clear 7)) (capture 700 (.clear 7)) 0
def partialValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation partialRequest.original [] (.error .unknownSensitivity partialStopped)

theorem partial_evaluate : StorageMediumRuntime.evaluate partialRequest.original = partialValue := by
  apply after_initialize _ (prepared 700) (initial 700 (.clear 7)) _ rfl rfl
  change runIndexed partialRequest.original.context
    [(partialCommand,0),(.remove (.file [10]),1)] (initial 700 (.clear 7)) = _
  exact runIndexed_failure _ _ _ _ _ _ _ rfl

end Fixture

def partialActual : Admitted partialRequest (evaluate partialRequest) := by
  let actual : PasswordObservation partialRequest (StorageMediumRuntime.evaluate partialRequest.original) :=
    Fixture.observation partialRequest
      (evaluation := StorageMediumRuntime.evaluate partialRequest.original)
      (StorageMediumRuntime.fail Fixture.partialStopped .unknownSensitivity)
      (Fixture.capture 700 (.clear 7)) List.mem_cons_self none none
      (by rw [Fixture.partial_evaluate]; rfl)
  refine ⟨rfl,actual,?_⟩
  dsimp only [PasswordConfigurationRuntime.evaluate]
  exact Fixture.inspected_execution partialRequest _ Fixture.partialValue
    (StorageMediumRuntime.fail Fixture.partialStopped .unknownSensitivity)
    (Fixture.capture 700 (.clear 7)) List.mem_cons_self none none rfl Fixture.partial_evaluate rfl

theorem initial_capture_survives_original_unknown_sensitivity :
    (evaluate partialRequest).runtime.error = some .unknownSensitivity ∧
    (evaluate partialRequest).runtime.continuation = .commandStopped 0 [.remove (.file [10])] ∧
    partialActual.value = 7 ∧ ¬ BindingComplete (evaluate partialRequest) := by
  refine ⟨rfl,rfl,rfl,original_error_excludes_complete (evaluate partialRequest) ?_⟩
  intro absent
  cases absent

def partialNonconfiguration : Request := {nonconfiguration with original := partialRequest.original}

theorem known_nonconfiguration_does_not_erase_original_error :
    (summarize (evaluate partialNonconfiguration)).observation = .notConfiguration ∧
    (evaluate partialNonconfiguration).runtime.error = some .unknownSensitivity ∧
    (evaluate partialNonconfiguration).runtime.continuation = .commandStopped 0 [.remove (.file [10])] := ⟨rfl,rfl,rfl⟩

theorem failure_and_view_errors_keep_prior_audit (history : List Audit) (views : List ViewAudit) :
    (execute evaluate partialRequest history).2 = history ++ [⟨700,summarize (evaluate partialRequest)⟩] ∧
    (observeBytes partialActual views).2 = views ++ [⟨700,⟨.bytes,.error .unknownValues⟩⟩] := ⟨rfl,rfl⟩

end CWE.PasswordConfigurationRuntimeExamples

/-! Independent test-only source mutants. Each changes observable execution,
typed values or audit. Counterexamples establish a real difference; failed
compilation is never counted as a semantic rejection. No FS/State/run loop is
copied. These definitions are not proposed production profile sources. -/
namespace CWE.PasswordConfigurationSourceMutants

open PasswordConfigurationRuntime PasswordConfigurationRuntimeExamples

def rejectAll (request : Request) : Evaluation request :=
  let original := evaluate request
  ⟨original.runtime,.error .unknownField⟩

def eraseOriginalError (request : Request) : Evaluation request :=
  let original := StorageMediumRuntime.evaluate request.original
  let runtime := {original with error := none,continuation := .complete}
  ⟨runtime,inspectRaw request runtime⟩

def discardCommandEffects (request : Request) : Evaluation request :=
  let runtime := StorageMediumRuntime.evaluate {request.original with commands := []}
  ⟨runtime,inspectRaw request runtime⟩

def erasePriorAudit (request : Request) (_history : List Audit) : Evaluation request × List Audit :=
  execute evaluate request []

/-- A test-only adversarial binder retains an actual captured record but
omits occurrence/version/site/slot correlation. The two additional controls
explicitly ignore the selected index or borrow another field's metadata. -/
private def uncorrelatedBinding (request : Request) (storageIndex : Nat) (borrowField : Bool) : Evaluation request :=
  let runtime := StorageMediumRuntime.evaluate request.original
  let observation : Except Failure (CoreOutcome request runtime) := do
    match evaluated : runtime.state with
    | .error _ => throw .runtimeUnavailable
    | .ok state =>
        if present : storageIndex < state.storage.length then
          let storage := state.storage[storageIndex]
          let fields ← CheckedInput.require .unknownFields request.fields
          let field ← if borrowField then
              (CheckedInput.require Failure.unknownField fields[0]?).map fun other => {other with key := request.field}
            else CheckedInput.lookupUnique .unknownField .ambiguousField request.field (fields.map fun field => (field.key,field))
          if selected : field.key = request.field then
            let bound : BoundField request runtime := ⟨state,evaluated,storage,List.getElem_mem present,field,selected⟩
            match configuration : field.configuration with
            | none => throw .unknownConfigurationRole
            | some false => pure (.notConfiguration bound configuration)
            | some true =>
                match password : field.password with
                | none => throw .unknownPasswordRole
                | some false => pure (.notPassword bound configuration password)
                | some true =>
                    match fieldIdentity : field.value with
                    | .knownAbsent => throw .knownAbsentValue
                    | .externalReference => throw .unresolvedExternalValue
                    | .present identity =>
                        if carried : DataProtectionProtocol.carries storage.carrier identity then
                          pure (.configured ⟨bound,configuration,password,identity,fieldIdentity,carried⟩)
                        else throw .informationMismatch
          else throw .unknownField
        else throw .unknownStorage
  ⟨runtime,observation⟩

def omitBindingCorrelation (request : Request) := uncorrelatedBinding request request.storage false
def ignoreStorageSelection (request : Request) := uncorrelatedBinding request 0 false
def borrowAnotherField (request : Request) := uncorrelatedBinding request request.storage true

def clearFallbackAfterProtectionError (request : Request) : Evaluation request :=
  let attempted := StorageMediumRuntime.evaluate request.original
  let runtime := match attempted.error,request.original.commands with
    | some (.operation .unknownCarrier),[.write site [.idealSealed _ information]] =>
        StorageMediumRuntime.evaluate {request.original with commands := [.write site [.clear information]]}
    | _,_ => attempted
  ⟨runtime,inspectRaw request runtime⟩

private def replaceError {Value} {request evaluation} (_actual : Admitted request evaluation)
    (inspection : Inspection) (reason : Failure) (replacement : Except Failure Value)
    (observed : Except Failure Value × List ViewAudit) (history : List ViewAudit) :
    Except Failure Value × List ViewAudit :=
  match observed.1 with
  | .error actualReason =>
      if actualReason = reason then recordView inspection request.original.occurrence replacement history else observed
  | .ok _ => observed

def missingBytesAsEmpty {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unknownValues (.ok ⟨actual.value,[]⟩) (bytesResponse actual history) history

def unsupportedCodecAsOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unsupportedEncoding ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def unknownEncodingAsOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unknownEncoding ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def inconsistentLedgerAsFirst {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  let firstValue := do
    let entries ← CheckedInput.require Failure.unknownValues request.values
    let entry ← CheckedInput.require Failure.unknownValue (entries.find? fun entry => entry.value.id == actual.value)
    pure entry.value
  replaceError actual .bytes .inconsistentValueIdentity firstValue (bytesResponse actual history) history

def uncheckedOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .invalidOctet ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def unknownFrameworkAsOther {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .frameworks .unknownFramework (.ok ⟨false,false⟩) (frameworksResponse actual history) history

def otherFrameworkAsJ2EE {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure FrameworkRoles × List ViewAudit :=
  let observed := frameworksResponse actual history
  match observed.1 with
  | .ok roles =>
      if roles = ⟨false,false⟩ then
        recordView .frameworks request.original.occurrence (.ok ⟨false,true⟩) history
      else observed
  | .error _ => observed

def unknownKnowledgeAsIgnorant {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  let replacement := do
    let actors ← CheckedInput.require Failure.unknownActors request.original.context.actors
    pure (actors.map fun actor => (actor,false))
  replaceError actual .readers .unknownKnowledge replacement (readersResponse actual history) history

def bytesWithoutAudit {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure PasswordValue × List ViewAudit :=
  ((bytesResponse actual history).1,history)

def writtenThenFailed : Request := {existing with original := {existing.original with
  context := {context with writable := [([10],true)]}
  commands := [.write (.file [10]) [.clear 0],.check .file (.file [10])]}}

def knownOther : Request := {existing with fields := some [
  ⟨existing.field,some true,some true,.present 7,some ⟨false,false⟩,none⟩]}
def knownOtherActual : Admitted knownOther (evaluate knownOther) := 
  Fixture.admittedClear none none (some ⟨false,false⟩) none none

def conflictingLedger : Request := {existing with values := some [
  ⟨⟨7,[]⟩,some .rawOctets⟩,⟨⟨7,[65]⟩,some .rawOctets⟩]}
def conflictingLedgerActual : Admitted conflictingLedger (evaluate conflictingLedger) := 
  Fixture.admittedClear none none none none
    (some [⟨⟨7,[]⟩,some .rawOctets⟩,⟨⟨7,[65]⟩,some .rawOctets⟩])

def atField (key : FieldKey) : Request := {existing with
  field := key
  fields := some [⟨key,some true,some true,.present 7,none,none⟩]}
def wrongOccurrence := atField {existing.field with occurrence := 701}
def wrongVersion := atField {existing.field with version := 1}
def wrongPath := atField {existing.field with canonicalPath := [99]}
def wrongNode := atField {existing.field with node := 2}
def wrongSlot : Request := {atField {existing.field with slot := 1} with original :=
  {existing.original with store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [700,0]⟩]}}
def unknownField : Request := {existing with field := {existing.field with field := 999}}
def unknownStorage : Request := {existing with storage := 999}

def protectionFailure : Request := {atField {existing.field with version := 1} with original := {existing.original with
  context := {context with codec := ⟨[(700,.clear 7)]⟩,writable := [([10],true)]}
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data []⟩]
  commands := [.write (.file [10]) [.idealSealed 50 7]]}}

def priorCoreAudit : List Audit := (execute evaluate existing []).2
def priorViewAudit : List ViewAudit := (observeBytes existingActual []).2

/-! Test-only shared data candidates. Every complete original prepare,
initial-capture, command, run and evaluation equation remains a proof goal.
No evaluator, command loop, failure selector or generated axiom is supplied. -/
section OriginalStorageStages
open StorageMediumRuntime

private def stageDirectory : FileInformationRuntime.Node := Fixture.directory

private def stageFile : FileInformationRuntime.Node := Fixture.file 700

private def stageWorld : World := Fixture.world 700

private def writtenPrepared : Prepared := Fixture.prepared 700

private def originalCapture : Storage := Fixture.capture 700 (.clear 7)

private def writtenInitial : Machine := Fixture.initial 700 (.clear 7)

private theorem written_prepare : prepare writtenThenFailed.original = .ok writtenPrepared := rfl
private theorem written_initialize :
    initializeStorage writtenThenFailed.original.context writtenPrepared.allocations writtenPrepared.machine =
      .ok () writtenInitial := rfl

private def writtenCommand : Command := .write (.file [10]) [.clear 0]
private def failingCheck : Command := .check .file (.file [10])
private def writtenWorld : World := {stageWorld with
  version := 1
  store := [stageDirectory,{stageFile with body := .data [0]}] }
private def writtenCapture : Storage :=
  ⟨writtenWorld,context.codec,.file [10],⟨1,.file 1⟩,0,.clear 0⟩
private def writtenAfterWrite : Machine := Fixture.stored writtenInitial writtenWorld writtenCapture writtenCommand

private def writtenAfterFailure : Machine := Fixture.checkFailed writtenAfterWrite writtenCapture 1

private theorem written_step :
    framed (.command 0) (.command writtenCommand)
      (perform writtenThenFailed.original.context writtenCommand) writtenInitial =
      .ok () writtenAfterWrite := rfl
private theorem check_step :
    framed (.command 1) (.command failingCheck)
      (perform writtenThenFailed.original.context failingCheck) writtenAfterWrite =
      .error .unknownSensitivity writtenAfterFailure := rfl
private theorem written_commands :
    writtenThenFailed.original.commands = [writtenCommand,failingCheck] := rfl
private theorem written_run :
    run writtenThenFailed.original.context writtenThenFailed.original.commands writtenInitial =
      .error .unknownSensitivity writtenAfterFailure := by
  rw [written_commands]
  change runIndexed writtenThenFailed.original.context
    [(writtenCommand,0),(failingCheck,1)] writtenInitial = _
  apply runIndexed_success _ _ _ _ _ _ _ written_step
  exact runIndexed_failure _ _ _ _ _ _ _ check_step
private def writtenValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation writtenThenFailed.original writtenPrepared.allocations
    (.error .unknownSensitivity writtenAfterFailure)
private theorem written_evaluate :
    StorageMediumRuntime.evaluate writtenThenFailed.original = writtenValue := 
  Fixture.after_initialize _ _ _ _ written_prepare written_initialize written_run

private def discardedRequest : StorageMediumRuntime.Request :=
  {writtenThenFailed.original with commands := []}
private theorem discarded_prepare : prepare discardedRequest = .ok writtenPrepared := rfl
private def discardedValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation discardedRequest writtenPrepared.allocations (.ok () writtenInitial)
private theorem discarded_evaluate :
    StorageMediumRuntime.evaluate discardedRequest = discardedValue := 
  Fixture.after_initialize _ _ _ _ discarded_prepare
    (show initializeStorage discardedRequest.context writtenPrepared.allocations writtenPrepared.machine =
      .ok () writtenInitial from written_initialize) (runIndexed_nil _ _)

private def protectionWorld : World := {stageWorld with
  store := [stageDirectory,{stageFile with body := .data []}] }
private def protectionPrepared : Prepared := ⟨machineAt protectionWorld,[]⟩
private def protectionInitial : Machine := {protectionPrepared.machine with
  trace := writtenInitial.trace
  frames := writtenInitial.frames }
private def protectionCommand : Command := .write (.file [10]) [.idealSealed 50 7]
private def protectionAfterFailure : Machine := {protectionInitial with
  trace := protectionInitial.trace ++ [.started (.command 0)]
  frames := protectionInitial.frames ++ [⟨.command 0,.command protectionCommand,.started⟩,
    ⟨.command 0,.command protectionCommand,.failed (.operation .unknownCarrier)⟩]
  failureAt := some (.command 0) }

private theorem protection_prepare :
    prepare protectionFailure.original = .ok protectionPrepared := rfl
private theorem protection_initialize :
    initializeStorage protectionFailure.original.context protectionPrepared.allocations protectionPrepared.machine =
      .ok () protectionInitial := rfl
private theorem protection_step :
    framed (.command 0) (.command protectionCommand)
      (perform protectionFailure.original.context protectionCommand) protectionInitial =
      .error (.operation .unknownCarrier) protectionAfterFailure := rfl
private theorem protection_commands : protectionFailure.original.commands = [protectionCommand] := rfl
private theorem protection_run :
    run protectionFailure.original.context protectionFailure.original.commands protectionInitial =
      .error (.operation .unknownCarrier) protectionAfterFailure := by
  rw [protection_commands]
  change runIndexed protectionFailure.original.context [(protectionCommand,0)] protectionInitial = _
  exact runIndexed_failure _ _ _ _ _ _ _ protection_step
private def protectionValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation protectionFailure.original protectionPrepared.allocations
    (.error (.operation .unknownCarrier) protectionAfterFailure)
private theorem protection_evaluate :
    StorageMediumRuntime.evaluate protectionFailure.original = protectionValue := 
  Fixture.after_initialize _ _ _ _ protection_prepare protection_initialize protection_run

private def clearCommand : Command := .write (.file [10]) [.clear 7]
private def clearRequest : StorageMediumRuntime.Request :=
  {protectionFailure.original with commands := [clearCommand]}
private def clearWorld : World := {protectionWorld with version := 1,store := stageWorld.store}
private def clearCapture : Storage :=
  ⟨clearWorld,protectionFailure.original.context.codec,.file [10],⟨1,.file 1⟩,700,.clear 7⟩
private def clearAfterWrite : Machine := Fixture.stored protectionInitial clearWorld clearCapture clearCommand

private theorem clear_prepare : prepare clearRequest = .ok protectionPrepared := rfl
private theorem clear_initialize :
    initializeStorage clearRequest.context protectionPrepared.allocations protectionPrepared.machine =
      .ok () protectionInitial := protection_initialize
private theorem clear_step :
    framed (.command 0) (.command clearCommand) (perform clearRequest.context clearCommand) protectionInitial =
      .ok () clearAfterWrite := rfl
private theorem clear_run : run clearRequest.context clearRequest.commands protectionInitial =
    .ok () clearAfterWrite := by
  change runIndexed clearRequest.context [(clearCommand,0)] protectionInitial = _
  apply runIndexed_success _ _ _ _ _ _ _ clear_step
  exact runIndexed_nil _ _
private def clearValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation clearRequest protectionPrepared.allocations (.ok () clearAfterWrite)
private theorem clear_evaluate : StorageMediumRuntime.evaluate clearRequest = clearValue := 
  Fixture.after_initialize _ _ _ _ clear_prepare clear_initialize clear_run

end OriginalStorageStages

theorem reject_all_has_a_real_legal_counterexample :
    (summarize (rejectAll existing)).observation = .error .unknownField ∧
    (summarize (evaluate existing)).observation = .admitted ∧ BindingComplete (evaluate existing) :=
  ⟨rfl,rfl,legitimate_binding_really_completes⟩

theorem erase_error_changes_original_typed_outcome :
    (eraseOriginalError partialRequest).runtime.error = none ∧
    (eraseOriginalError partialRequest).runtime.continuation = .complete ∧
    (evaluate partialRequest).runtime.error = some .unknownSensitivity ∧
    (evaluate partialRequest).runtime.continuation = .commandStopped 0 [.remove (.file [10])] := ⟨rfl,rfl,rfl,rfl⟩

theorem erased_effects_change_the_actual_world :
    ((evaluate writtenThenFailed).runtime.state.toOption.map fun state => state.world.version) = some 1 ∧
    ((discardCommandEffects writtenThenFailed).runtime.state.toOption.map fun state => state.world.version) = some 0 := by
  constructor
  · change (StorageMediumRuntime.evaluate writtenThenFailed.original).state.toOption.map
      (fun state => state.world.version) = some 1
    rw [written_evaluate]
    rfl
  · change (StorageMediumRuntime.evaluate discardedRequest).state.toOption.map
      (fun state => state.world.version) = some 0
    rw [discarded_evaluate]
    rfl

theorem erased_history_is_observably_shorter :
    (erasePriorAudit existing priorCoreAudit).2.length = 1 ∧
    (execute evaluate existing priorCoreAudit).2.length = 2 := ⟨rfl,rfl⟩

theorem another_occurrence_is_not_the_original_boundary :
    (summarize (evaluate wrongOccurrence)).observation = .error .occurrenceMismatch ∧
    (summarize (omitBindingCorrelation wrongOccurrence)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_version_is_not_the_original_snapshot :
    (summarize (evaluate wrongVersion)).observation = .error .versionMismatch ∧
    (summarize (omitBindingCorrelation wrongVersion)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_path_is_not_the_selected_file :
    (summarize (evaluate wrongPath)).observation = .error .siteMismatch ∧
    (summarize (omitBindingCorrelation wrongPath)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_node_is_not_the_selected_resource :
    (summarize (evaluate wrongNode)).observation = .error .resourceMismatch ∧
    (summarize (omitBindingCorrelation wrongNode)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_slot_cannot_supply_the_same_password_field :
    (summarize (evaluate wrongSlot)).observation = .error .handleMismatch ∧
    (summarize (omitBindingCorrelation wrongSlot)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_field_cannot_supply_missing_role_metadata :
    (summarize (evaluate unknownField)).observation = .error .unknownField ∧
    (summarize (borrowAnotherField unknownField)).observation = .admitted := ⟨rfl,rfl⟩

theorem missing_storage_selection_does_not_fall_back_to_first_record :
    (summarize (evaluate unknownStorage)).observation = .error .unknownStorage ∧
    (summarize (ignoreStorageSelection unknownStorage)).observation = .admitted := ⟨rfl,rfl⟩

/-- Expose only the mutant runtime projection before computing its known branch. -/
private theorem clearFallback_runtime (request : Request) (site : StorageMediumRuntime.Site)
    (key information : Nat)
    (failed : (StorageMediumRuntime.evaluate request.original).error = some (.operation .unknownCarrier))
    (commands : request.original.commands = [.write site [.idealSealed key information]]) :
    (clearFallbackAfterProtectionError request).runtime =
      StorageMediumRuntime.evaluate {request.original with commands := [.write site [.clear information]]} := by
  change (match (StorageMediumRuntime.evaluate request.original).error,request.original.commands with
    | some (.operation .unknownCarrier),[.write location [.idealSealed _ value]] =>
        StorageMediumRuntime.evaluate {request.original with commands := [.write location [.clear value]]}
    | _,_ => StorageMediumRuntime.evaluate request.original) = _
  rw [failed,commands]

private def storageCarriers (runtime : StorageMediumRuntime.Evaluation) :
    Option (List StorageMediumRuntime.Carrier) :=
  runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier

private theorem storageCarriers_of_execution (actual expected : StorageMediumRuntime.Evaluation)
    (executed : actual = expected) (result : Option (List StorageMediumRuntime.Carrier))
    (projected : storageCarriers expected = result) : storageCarriers actual = result :=
  (congrArg storageCarriers executed).trans projected

theorem failed_protection_does_not_emit_a_clear_fallback :
    (evaluate protectionFailure).runtime.error = some (.operation .unknownCarrier) ∧
    ((evaluate protectionFailure).runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier) = some [] ∧
    (clearFallbackAfterProtectionError protectionFailure).runtime.error = none ∧
    ((clearFallbackAfterProtectionError protectionFailure).runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier) =
      some [.clear 7] := by
  have protectionError : (StorageMediumRuntime.evaluate protectionFailure.original).error =
      some (.operation .unknownCarrier) :=
    (congrArg StorageMediumRuntime.Evaluation.error protection_evaluate).trans rfl
  have fallbackRuntime : (clearFallbackAfterProtectionError protectionFailure).runtime = clearValue :=
    (clearFallback_runtime protectionFailure (.file [10]) 50 7 protectionError protection_commands).trans clear_evaluate
  have protectedEmpty : storageCarriers protectionValue = some [] := rfl
  have clearPresent : storageCarriers clearValue = some [.clear 7] := rfl
  have protectedCarriers := storageCarriers_of_execution _ _ protection_evaluate _ protectedEmpty
  have fallbackCarriers := storageCarriers_of_execution _ _ fallbackRuntime _ clearPresent
  have fallbackError := congrArg StorageMediumRuntime.Evaluation.error fallbackRuntime
  have clearNoError : clearValue.error = none := rfl
  exact ⟨protectionError,protectedCarriers,fallbackError.trans clearNoError,fallbackCarriers⟩

theorem missing_values_changes_error_to_present_empty :
    (bytesResponse existingActual []).1 = .error .unknownValues ∧
    (missingBytesAsEmpty existingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem unsupported_encoding_changes_error_to_raw_value :
    (bytesResponse unsupportedEncodingActual []).1 = .error .unsupportedEncoding ∧
    (unsupportedCodecAsOctets unsupportedEncodingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem unknown_encoding_is_not_an_approved_raw_codec :
    (bytesResponse unknownEncodingActual []).1 = .error .unknownEncoding ∧
    (unknownEncodingAsOctets unknownEncodingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem conflicting_identity_cannot_choose_a_convenient_empty_value :
    (bytesResponse conflictingLedgerActual []).1 = .error .inconsistentValueIdentity ∧
    (inconsistentLedgerAsFirst conflictingLedgerActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem invalid_octet_changes_error_to_unchecked_value :
    (bytesResponse invalidOctetActual []).1 = .error .invalidOctet ∧
    (uncheckedOctets invalidOctetActual []).1 = .ok ⟨7,[256]⟩ := ⟨rfl,rfl⟩

theorem unknown_framework_changes_error_to_known_other :
    (frameworksResponse existingActual []).1 = .error .unknownFramework ∧
    (unknownFrameworkAsOther existingActual []).1 = .ok ⟨false,false⟩ := ⟨rfl,rfl⟩

theorem generic_platform_is_not_an_actual_j2ee_role :
    (frameworksResponse knownOtherActual []).1 = .ok ⟨false,false⟩ ∧
    (otherFrameworkAsJ2EE knownOtherActual []).1 = .ok ⟨false,true⟩ := ⟨rfl,rfl⟩

theorem unavailable_knowledge_is_not_known_ignorance :
    (readersResponse potentialReaderActual []).1 = .error .unknownKnowledge ∧
    (unknownKnowledgeAsIgnorant potentialReaderActual []).1 = .ok [(3,false)] := ⟨rfl,rfl⟩

theorem missing_error_audit_changes_full_view_history :
    (bytesResponse existingActual priorViewAudit).1 = .error .unknownValues ∧
    (bytesWithoutAudit existingActual priorViewAudit).1 = .error .unknownValues ∧
    (bytesResponse existingActual priorViewAudit).2.length = 2 ∧
    (bytesWithoutAudit existingActual priorViewAudit).2.length = 1 := ⟨rfl,rfl,rfl,rfl⟩

end CWE.PasswordConfigurationSourceMutants
