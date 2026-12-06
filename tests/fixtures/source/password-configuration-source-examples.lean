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
