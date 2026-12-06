import Vulnology.Theories.Material
import Vulnology.CWE.ExpiredKeyUse
import Vulnology.Theories.Ed25519VerifySource
import Vulnology.Theories.CheckedAssessment
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.ExpiredKeySource

open CredentialExpirationInput (Key Kind Boundary Expiration Record)
deriving instance Lean.FromJson for Kind, Boundary, Expiration, Record

abbrev Input := SourcePolicy.Invocation

/-- The registry and the public key material belong to an independent approval.
Registry deadlines and observations both use Unix seconds. -/
structure Approval where
  scope : SourcePolicy.Scope
  usage : String
  report : Ed25519VerifySource.Report
  key : Key
  publicKeyHex : String
  registry : Option (List (Key × Record))
  deriving Lean.FromJson

structure Clock where
  occurrence : Nat
  unixSeconds : Nat
  deriving Lean.FromJson

structure Environment where
  scope : SourcePolicy.Scope
  usage : String
  occurrence : Nat
  call : SourceByteSpan
  binding : Option Nat
  key : Option Key
  publicKeyHex : Option String
  consumed : Option Bool
  clock : Option Clock
  deriving Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | metadata (reason : CredentialExpirationInput.Failure)
  | missingApproval | missingEnvironment | wrongApprovalScope | wrongEnvironmentScope
  | emptyUsage | differentUsage | differentReport | differentOccurrence | differentCall
  | missingBinding | differentBinding | missingIdentity | differentIdentity
  | missingMaterial | invalidPublicKey | differentPublicKey | wrongRecordKind
  | missingConsumption | staleClock
  deriving DecidableEq

def inspect (report : Ed25519VerifySource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure ExpiredKeyUse.Observation := do
  let keySite ← (report.keyBinding input.toScope input.source).mapError Failure.source
  let a ← CheckedInput.require .missingApproval approval
  let e ← CheckedInput.require .missingEnvironment environment
  if a.scope != input.toScope then throw .wrongApprovalScope
  if e.scope != input.toScope then throw .wrongEnvironmentScope
  if input.usage.isEmpty then throw .emptyUsage
  if a.usage != input.usage || e.usage != input.usage then throw .differentUsage
  if a.report != report then throw .differentReport
  if e.occurrence != input.occurrence then throw .differentOccurrence
  if e.call != report.call then throw .differentCall
  let binding ← CheckedInput.require .missingBinding e.binding
  if binding != keySite then throw .differentBinding
  let key ← CheckedInput.require .missingIdentity e.key
  if key != a.key then throw .differentIdentity
  let bytes ← CheckedInput.require .missingMaterial e.publicKeyHex
  if a.publicKeyHex.length != 64 || !(a.publicKeyHex.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    throw .invalidPublicKey
  if bytes != a.publicKeyHex then throw .differentPublicKey
  let consumed ← CheckedInput.require .missingConsumption e.consumed
  if e.clock.any (fun clock => clock.occurrence != input.occurrence) then throw .staleClock
  let known ← (CredentialExpirationInput.admit ⟨a.registry, e.clock.map Clock.unixSeconds⟩
    ⟨input.occurrence, key.1, some key.2⟩).mapError Failure.metadata
  if known.record.kind != .key then throw .wrongRecordKind
  return ⟨input.occurrence, key, .cryptographicKey, consumed, known.key, known.context⟩

def assess (report : Ed25519VerifySource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map ExpiredKeyUse.Observation.violated

def execute (report : Ed25519VerifySource.Report) (input : Input) (approval : Option Approval)
    (environment : Option Environment) (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assess report input approval environment) history

theorem positive_iff (report input approval environment) :
    assess report input approval environment = .ok true ↔ ∃ o, inspect report input approval environment = .ok o ∧
      UseOfKeyPastExpiration o.use o.context o.occurrence o.selected :=
  CheckedAssessment.positive_iff _ _ _ ExpiredKeyUse.Observation.violated_iff

theorem negative_iff (report input approval environment) :
    assess report input approval environment = .ok false ↔ ∃ o, inspect report input approval environment = .ok o ∧
      ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected :=
  CheckedAssessment.negative_iff _ _ _ ExpiredKeyUse.Observation.violated_iff

theorem exact_error (report input approval environment reason) :
    assess report input approval environment = .error reason ↔ inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.ExpiredKeySource
