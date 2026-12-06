import Vulnology.CWE.DataProtectionModel

/-! Executable symbolic carriers. Handles are opaque fixture identities, not
real secret bytes. Ideal sealed carriers are recoverable only with an approved
key capability; this is an ideal cryptography interpretation, not a proof of a
cipher implementation. Host-approved actual peers, access and key knowledge
must be bound to the source execution. Public encoding is still cleartext;
weak encryption remains encryption but can fail confidentiality. -/
namespace CWE.DataProtectionProtocol

abbrev Location := DataLocation Nat Nat

inductive Carrier where
  | clear (information : Nat)
  | publicEncoding (information : Nat)
  | idealSealed (key information : Nat)
  | weakCipher (information : Nat)
  deriving DecidableEq

def carries : Carrier → Nat → Prop
  | .clear value, information | .publicEncoding value, information |
      .idealSealed _ value, information | .weakCipher value, information => value = information

instance (carrier information) : Decidable (carries carrier information) := by
  cases carrier <;> dsimp [carries] <;> infer_instance

def encrypted : Carrier → Prop
  | .idealSealed _ _ | .weakCipher _ => True
  | .clear _ | .publicEncoding _ => False

def cleartext : Carrier → Prop
  | .clear _ | .publicEncoding _ => True
  | .idealSealed _ _ | .weakCipher _ => False

structure Login where
  username : Nat
  password : Nat
  client : Nat
  server : Nat
  deriving DecidableEq

structure Request where
  occurrence : Nat
  information : Nat
  location : Location
  sensitive : Bool
  critical : Bool
  credential : Bool
  productSphere : Nat
  sphereAccess : List (Nat × Nat)
  observable : List (Nat × Location)
  authorized : List (Nat × Nat)
  knownKeys : List (Nat × Nat)
  login : Option Login
  sourceEndpoint : Nat
  targetEndpoint : Nat
  key : Option Nat
  sealAvailable : Bool
  authenticatedPeer : Bool
  tlsLabel : Bool
  deriving DecidableEq

/-- Actual output is indexed by its original occurrence and boundary.
No output for another occurrence/channel can inhabit this execution result. -/
structure Artifact (occurrence : Nat) (location : Location) where
  carrier : Carrier
  deriving DecidableEq

def Artifact.occurrence {occurrence location} (_ : Artifact occurrence location) : Nat := occurrence
def Artifact.location {occurrence location} (_ : Artifact occurrence location) : Location := location

/-- Untrusted/uninterpreted metadata cannot be used as an execution result. -/
structure UnboundArtifact where
  occurrence : Nat
  location : Location
  carrier : Carrier
  deriving DecidableEq

inductive Failure where
  | missingKey | protectionFailed | exposedKey | unauthenticatedPeer
  deriving DecidableEq

inductive Result (occurrence : Nat) (location : Location) where
  | emitted (artifact : Artifact occurrence location)
  | error (reason : Failure)
  deriving DecidableEq

abbrev Operation := (request : Request) → Result request.occurrence request.location

/-- All known key capabilities belong to actors authorized for THIS
information. The list is an approved complete key-exposure interpretation. -/
def KeyProtected (request : Request) (key : Nat) : Prop :=
  ∀ entry ∈ request.knownKeys, entry.2 = key → (entry.1, request.information) ∈ request.authorized

instance (request key) : Decidable (KeyProtected request key) :=
  inferInstanceAs (Decidable (∀ entry ∈ request.knownKeys, entry.2 = key →
    (entry.1, request.information) ∈ request.authorized))

def peerRequired : Location → Bool
  | .stored _ => false
  | .transmitted _ => true

def emit (request : Request) (carrier : Carrier) : Result request.occurrence request.location :=
  .emitted ⟨carrier⟩

def repaired (request : Request) : Result request.occurrence request.location :=
  match request.key with
  | none => .error .missingKey
  | some key =>
    if request.sealAvailable then
      if KeyProtected request key then
        if peerRequired request.location && !request.authenticatedPeer then .error .unauthenticatedPeer
        else emit request (.idealSealed key request.information)
      else .error .exposedKey
    else .error .protectionFailed

/-- Analysis failure is not a failed execution and cannot be projected by
`handling` as an execution with no artifact. Only known evidence returns an
observed artifact; the host must still bind it to an actual execution. -/
inductive ObservationFailure where
  | unknownRepresentation | occurrenceMismatch | locationMismatch
  deriving DecidableEq

def interpretObserved (request : Request) (representation : Option UnboundArtifact) :
    Except ObservationFailure (Artifact request.occurrence request.location) :=
  match representation with
  | none => .error .unknownRepresentation
  | some output =>
    if output.occurrence = request.occurrence then
      if output.location = request.location then .ok ⟨output.carrier⟩
      else .error .locationMismatch
    else .error .occurrenceMismatch

inductive AuditResult where
  | emitted
  | observed
  | error (reason : Failure)
  | observationError (reason : ObservationFailure)
  deriving DecidableEq

def Result.audit {occurrence location} : Result occurrence location → AuditResult
  | .emitted _ => .emitted
  | .error reason => .error reason

/-- No information, carrier payload or key material is logged. -/
structure Audit where
  occurrence : Nat
  result : AuditResult
  deriving DecidableEq

def execute (operation : Operation) (request : Request) (history : List Audit) : Result request.occurrence request.location × List Audit :=
  let result := operation request
  (result, history ++ [⟨request.occurrence, result.audit⟩])

def observationAudit {occurrence location} : Except ObservationFailure (Artifact occurrence location) → AuditResult
  | .ok _ => .observed
  | .error reason => .observationError reason

/-- Observation errors use the same redacted append-only audit mechanism,
without becoming execution results or fabricated absent artifacts. -/
def observe (request : Request) (representation : Option UnboundArtifact) (history : List Audit) :
    Except ObservationFailure (Artifact request.occurrence request.location) × List Audit :=
  let result := interpretObserved request representation
  (result, history ++ [⟨request.occurrence, observationAudit result⟩])

def artifact {occurrence location} : Result occurrence location → Option (Carrier × Location)
  | .emitted output => some (output.carrier, output.location)
  | .error _ => none

/-- Carrier recovery depends only on the independently known key capabilities.
Other runtimes need not construct unrelated transmission/request metadata. -/
def recoverableWith (knownKeys : List (Nat × Nat)) (actor : Nat) : Carrier → Nat → Prop
  | .idealSealed key value, information => value = information ∧ (actor, key) ∈ knownKeys
  | .clear value, information | .publicEncoding value, information |
      .weakCipher value, information => value = information

instance (knownKeys actor carrier information) : Decidable (recoverableWith knownKeys actor carrier information) := by
  cases carrier <;> dsimp [recoverableWith] <;> infer_instance

def recovers (request : Request) (actor : Nat) (carrier : Carrier) (information : Nat) : Prop :=
  recoverableWith request.knownKeys actor carrier information

instance (request actor carrier information) : Decidable (recovers request actor carrier information) := by
  exact inferInstanceAs (Decidable (recoverableWith request.knownKeys actor carrier information))

def handling (operation : Operation) (request : Request) : DataHandling Unit Nat Carrier Nat Nat where
  inScope := fun _ => True
  reached := fun _ => True
  information := fun _ => request.information
  artifact := fun _ => artifact (operation request)
  carries := carries
  sensitive := fun information => information = request.information ∧ request.sensitive = true
  critical := fun information => information = request.information ∧ request.critical = true
  encryptedBefore := fun _ carrier _ information => carries carrier information ∧ encrypted carrier
  cleartext := fun carrier information => carries carrier information ∧ cleartext carrier
  cleartext_not_encrypted := by
    intro _ carrier _ information readable sealed
    cases carrier <;> simp_all [cleartext, encrypted]

def storage (operation : Operation) (request : Request) : StorageControlSpheres Unit Nat Carrier Nat Nat Nat where
  handling := handling operation request
  productSphere := fun _ => request.productSphere
  mightAccess := fun sphere resource => (sphere, resource) ∈ request.sphereAccess

def disclosure (operation : Operation) (request : Request) : DataDisclosure Unit Nat Carrier Nat Nat Nat where
  handling := handling operation request
  authorized := fun actor information => (actor, information) ∈ request.authorized
  canObserve := fun actor location carrier => (actor, location) ∈ request.observable ∧
    artifact (operation request) = some (carrier, location)
  canRecover := recovers request

def credentials (operation : Operation) (request : Request) : CredentialProtection Unit Nat Carrier Nat Nat Nat where
  disclosure := disclosure operation request
  authenticationCredential := fun information => information = request.information ∧ request.credential = true

/-- For this fixture, adequacy means ideal sealing with a protected key and
an attested intended peer. Physical-channel alternatives remain expressible
in the abstract LoginProtection model, without changing this chosen policy. -/
def channelEndpoints (request : Request) (channel : Nat) : Option (Nat × Nat) :=
  if request.location = .transmitted channel then some (request.sourceEndpoint, request.targetEndpoint) else none

def Adequate (request : Request) (carrier : Carrier) (channel : Nat) : Prop :=
  match carrier with
  | .idealSealed key information => information = request.information ∧ KeyProtected request key ∧
      request.location = .transmitted channel ∧ request.authenticatedPeer = true
  | .clear _ | .publicEncoding _ | .weakCipher _ => False

def loginModel (operation : Operation) (request : Request) (login : Login) : LoginProtection Unit Nat Carrier Nat Nat Nat where
  handling := handling operation request
  loginPage := fun _ => request.login = some login
  username := fun _ => login.username
  password := fun _ => login.password
  client := fun _ => login.client
  server := fun _ => login.server
  channelEndpoints := channelEndpoints request
  adequate := fun _ carrier channel _ => Adequate request carrier channel

/-- Deliberate mutations used by the checked corpus. -/
def raw (request : Request) : Result request.occurrence request.location := emit request (.clear request.information)
def encoded (request : Request) : Result request.occurrence request.location := emit request (.publicEncoding request.information)
def weak (request : Request) : Result request.occurrence request.location := emit request (.weakCipher request.information)
def trustTLSLabel (request : Request) : Result request.occurrence request.location :=
  if request.tlsLabel then raw request else repaired request

def fallbackOnFailure (request : Request) : Result request.occurrence request.location :=
  match repaired request with
  | .error _ => raw request
  | result@(.emitted _) => result

def ignoreKeyExposure (request : Request) : Result request.occurrence request.location :=
  match request.key with
  | none => .error .missingKey
  | some key => emit request (.idealSealed key request.information)

def wrongInformation (request : Request) : Result request.occurrence request.location := emit request (.idealSealed 99 (request.information + 1))
/-- These external records are deliberately not actual execution Results.
Binding failures remain analysis errors, never successful no-output executions. -/
def wrongLocation (request : Request) : Except ObservationFailure (Artifact request.occurrence request.location) :=
  interpretObserved request (some ⟨request.occurrence, .transmitted 8, .idealSealed 50 request.information⟩)

def wrongOccurrence (request : Request) : Except ObservationFailure (Artifact request.occurrence request.location) :=
  interpretObserved request (some ⟨request.occurrence + 1, request.location, .clear request.information⟩)

theorem repaired_emitted {request output} (emitted : repaired request = .emitted output) :
    ∃ key, output = ⟨.idealSealed key request.information⟩ ∧
      KeyProtected request key ∧ (peerRequired request.location = true → request.authenticatedPeer = true) := by
  unfold repaired at emitted
  split at emitted
  · contradiction
  · rename_i key selected
    split at emitted
    · split at emitted
      · rename_i secure
        split at emitted
        · contradiction
        · rename_i peer
          cases emitted
          refine ⟨key, rfl, secure, ?_⟩
          intro required
          cases authenticated : request.authenticatedPeer <;> simp_all
      · contradiction
    · contradiction

theorem execute_preserves_history (operation request history) :
    List.IsPrefix history (execute operation request history).2 := by
  exact ⟨[⟨request.occurrence, (operation request).audit⟩], rfl⟩

theorem execute_retains_error {operation request history reason}
    (failed : operation request = .error reason) :
    (execute operation request history).2 = history ++ [⟨request.occurrence, .error reason⟩] := by
  simp [execute, failed, Result.audit]

end CWE.DataProtectionProtocol
