import Vulnology.CWE.PasswordEncoding
import Vulnology.CWE.StoredPasswordRecovery
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.CredentialAcquisitionProtocol
import Vulnology.CWE.ControlAuditRuntime

/-! Thin finite interpretations reuse the original carrier operations and bounded
acquisition evaluator. Complete recovery errors remain typed, and redacted
logging uses the shared append-only audit transport. This is a symbolic
interpretation, not a cipher implementation or an unbounded cracker. -/
namespace CWE.PasswordRepresentationProtocol

open DataProtectionProtocol

inductive RecoveryFailure where
  | unknownKeys
  | acquisition (reason : CredentialAcquisitionProtocol.Failure)
  deriving DecidableEq

/-- The same stored/transmitted output used by the original handling model. -/
def representedOutput (choice : Representation) : Operation :=
  fun request => emit request (represent choice request.information)

def passwords (choice : Representation) (request : Request) (isPassword : Bool) :
    StoredPasswords Unit Nat Carrier Nat Nat where
  handling := DataProtectionProtocol.handling (representedOutput choice) request
  password := fun information => information = request.information ∧ isPassword = true

/-- Access binds the actual original carrier/resource, without granting a key
or treating an authorized reader as an unauthorized attacker. -/
def AvailableStoredInput (choice : Representation) (request : Request)
    (actor : Nat) (carrier : Carrier) (resource : Nat) : Prop :=
  request.location = .stored resource ∧
    carrier = represent choice request.information ∧
    (actor, request.location) ∈ request.observable

def directModel (choice : Representation) (request : Request) (isPassword : Bool)
    (keys : Option (List (Nat × Nat))) (budget : Nat) :
    StoredPasswordRecovery Unit Nat Carrier Nat Nat Nat Unit RecoveryFailure where
  passwords := passwords choice request isPassword
  availableInput := fun _ actor carrier resource _ => AvailableStoredInput choice request actor carrier resource
  feasible := fun _ _ _ => 0 < budget
  produces := fun _ actor _ => recoverCarrier .unknownKeys keys actor (represent choice request.information)

/-- This adapter retains the exact original acquisition error constructor.
It never uses the credential-acquisition model's error-to-none projection. -/
def acquisitionOutcome : CredentialAcquisitionProtocol.Result → Except RecoveryFailure (Option Nat)
  | .obtained information => .ok (some information)
  | .error reason => .error (.acquisition reason)

def dictionaryModel (choice : Representation) (request : Request) (isPassword : Bool)
    (context : CredentialAcquisitionProtocol.Context) :
    StoredPasswordRecovery Unit Nat Carrier Nat Nat Nat CredentialAcquisitionProtocol.Plan RecoveryFailure where
  passwords := passwords choice request isPassword
  availableInput := fun _ actor carrier resource plan =>
    AvailableStoredInput choice request actor carrier resource ∧
      plan.method = .guess ∧ ∃ candidate, CredentialAcquisitionProtocol.candidate context plan = some candidate
  feasible := fun _ _ plan => plan.index + 1 ≤ context.budget
  produces := fun _ _ plan => acquisitionOutcome (CredentialAcquisitionProtocol.run context plan)

inductive RecoverySummary where
  | recovered
  | absent
  | error (reason : RecoveryFailure)
  deriving DecidableEq

/-- Redact recovered values while retaining known absence and every exact error. -/
def summarizeRecovery : Except RecoveryFailure (Option Nat) → RecoverySummary
  | .ok (some _) => .recovered
  | .ok none => .absent
  | .error reason => .error reason

abbrev RecoveryAudit := AuditedEvaluation.Audit RecoverySummary

/-- The original result and every prior audit entry are retained. No password,
carrier payload, key material or dictionary candidate enters the summary. -/
def recordRecovery (occurrence : Nat) (result : Except RecoveryFailure (Option Nat))
    (history : List RecoveryAudit) : Except RecoveryFailure (Option Nat) × List RecoveryAudit :=
  AuditedEvaluation.record summarizeRecovery occurrence result history

structure EncodingRequest where
  information : Nat
  choice : Representation
  performed : Bool
  deriving DecidableEq

/-- The actual output retains both the carrier and the mechanism chosen by
this same operation. An unrelated declared weak mechanism is not consulted. -/
def encode (information : Nat) (choice : Representation) : Carrier × Representation :=
  (represent choice information, choice)

def WeakMechanism (choice : Representation) (carrier : Carrier) : Prop :=
  (choice = .publicEncoding ∧ ∃ information, carrier = .publicEncoding information) ∨
  (choice = .weakCipher ∧ ∃ information, carrier = .weakCipher information)

def encodingModel (request : EncodingRequest) : PasswordEncoding Unit Nat Carrier Representation Nat where
  coding := {
    representation := {
      transformation := {
        inScope := fun _ => True
        input := fun _ => request.information
        output := fun _ => encode request.information request.choice
        performed := fun _ input output => request.performed = true ∧
          input = request.information ∧ encode input request.choice = output
        required := fun _ output => ¬ WeakMechanism output.2 output.1 }
      sourceMeaning := fun _ information meaning => information = meaning
      targetMeaning := fun _ output meaning => carries output.1 meaning }
    direction := .encode }
  password := fun information => information = 42
  weakOrTrivial := fun _ choice carrier => WeakMechanism choice carrier

end CWE.PasswordRepresentationProtocol
