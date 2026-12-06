import Vulnology.CWE.ProcessInformationRuntime

/-! Models are sealed to actual complete or partial evaluation. Their context
requires successful admission; unknown input is an explicit evaluation error,
not an empty/safe model. Canonical process identity is the (OS,pid) pair, so two
opaque refs cannot manufacture another process. Source state is never supplied
by a caller as the alleged execution. -/
namespace CWE.ProcessInformationRuntime

abbrev Identity := Nat × Nat

def identity (actual : Process) : Identity := (actual.operatingSystem,actual.pid)

def contains (carriers : List Carrier) (value : Nat) : Prop :=
  ∃ carrier ∈ carriers, DataProtectionProtocol.carries carrier value

def unencrypted (carriers : List Carrier) (value : Nat) : Prop :=
  ∃ carrier ∈ carriers, DataProtectionProtocol.carries carrier value ∧ DataProtectionProtocol.cleartext carrier

structure InvocationArtifact where
  invocation : Invocation
  element : Element
  deriving DecidableEq

def storedAt (request : Request) (occurrence : Nat) (storage : Storage) : Prop :=
  storage ∈ (evaluate request).state.storage ∧ storage.occurrence = occurrence

def invocationElementAt (request : Request) (occurrence : Nat) (artifact : InvocationArtifact) : Prop :=
  artifact.invocation ∈ (evaluate request).state.invocations ∧
  artifact.invocation.occurrence = occurrence ∧ artifact.element ∈ artifact.invocation.elements

def environmentModel (request : Request) (context : ProcessContext)
    (_actual : (evaluate request).context = some context) :
    EnvironmentVariableInformation Nat (Identity × Nat) Storage Nat where
  content := {
    inScope := fun occurrence => ∃ storage, storedAt request occurrence storage
    produced := storedAt request
    contains := fun storage value => contains storage.carriers value
    sensitive := fun value =>
      CheckedInput.lookupUnique Failure.unknownSensitivity Failure.ambiguousSensitivity
        value context.sensitivity = .ok true }
  stored := fun occurrence slot storage =>
    storedAt request occurrence storage ∧ slot = (identity storage.process,storage.name)
  unencrypted := fun storage value => unencrypted storage.carriers value

def invocationModel (request : Request) (context : ProcessContext)
    (_actual : (evaluate request).context = some context) :
    ProcessInvocationInformation Nat Identity Nat InvocationArtifact Nat where
  content := {
    inScope := fun occurrence => ∃ artifact, invocationElementAt request occurrence artifact
    produced := invocationElementAt request
    contains := fun artifact value => contains artifact.element.carriers value
    sensitive := fun value =>
      CheckedInput.lookupUnique Failure.unknownSensitivity Failure.ambiguousSensitivity
        value context.sensitivity = .ok true }
  system := Prod.fst
  existsOnSystem := fun process => ∃ actual ∈ (evaluate request).state.processes, identity actual = process
  invoked := fun occurrence process => ∃ invocation ∈ (evaluate request).state.invocations,
    invocation.occurrence = occurrence ∧ identity invocation.process = process
  element := fun occurrence process artifact =>
    invocationElementAt request occurrence artifact ∧ identity artifact.invocation.process = process
  canObserve := fun observer artifact => ∃ actual ∈ (evaluate request).state.processes,
    identity actual = observer ∧
    permissionWith artifact.invocation.visibility (evaluate request).state.toMachine actual.reference
      artifact.invocation.process.reference artifact.element.kind = .ok .allowed
  canRecover := fun observer artifact value => ∃ actual ∈ (evaluate request).state.processes,
    identity actual = observer ∧ ∃ carrier ∈ artifact.element.carriers,
      recoverCarrier artifact.invocation.knownKeys actual.reference carrier = .ok (some value)

/-- Actual metadata reads remain an independent observation. Neither named
CWE predicate refers to this reading history. -/
def readValues (actual : Evaluation) : List Nat :=
  actual.state.recoveries.flatMap Recovery.content

end CWE.ProcessInformationRuntime
