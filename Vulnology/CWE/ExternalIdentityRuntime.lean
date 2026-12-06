import Vulnology.CWE.ExternalIdentityInput
import Vulnology.CWE.ControlAuditRuntime

namespace CWE.ExternalIdentityRuntime

open ExternalIdentityInput

/-- Complete comparisons for this approved challenge/response protocol.
Values are actually compared; a nonce alone does not establish the binding.
The host must justify that matching this protocol establishes channel control.
No cryptographic unforgeability or channel secrecy is inferred from Nat values. -/
def fullChecks (known : Known) : List (Check × Bool) :=
  match known.response with
  | none => [(.responsePresent, false)]
  | some reply => [
      (.responsePresent, true),
      (.account, known.challenge.account == known.association.account.2.1),
      (.user, known.challenge.user == known.association.user),
      (.identifier, known.challenge.identifier == known.association.identifier),
      (.delivery, known.challenge.deliveredTo == some known.association.identifier),
      (.challenge, reply.challenge == known.challengeKey),
      (.responseUser, reply.user == known.association.user),
      (.nonce, reply.nonce == known.challenge.nonce),
      (.notBefore, decide (known.challenge.issuedAt ≤ known.now)),
      (.notExpired, decide (known.now < known.challenge.expiresAt)),
      (.unused, !known.alreadyUsed)]

structure Verification where
  checks : List (Check × Bool)
  accepted : Bool
  deriving DecidableEq

def inspect (checks : List (Check × Bool)) : Verification := ⟨checks, checks.all Prod.snd⟩

def verify (known : Known) : Verification := inspect (fullChecks known)

def Verified (known : Known) : Option Verification → Prop
  | none => False
  | some actual => actual.accepted = true ∧
    (∀ required ∈ fullChecks known, required ∈ actual.checks) ∧ actual.checks.all Prod.snd = true

instance (known : Known) (actual : Option Verification) : Decidable (Verified known actual) :=
  match actual with
  | none => isFalse id
  | some actual => inferInstanceAs (Decidable (actual.accepted = true ∧
      (∀ required ∈ fullChecks known, required ∈ actual.checks) ∧ actual.checks.all Prod.snd = true))

theorem complete_verification_is_verified (known) (accepted : (verify known).accepted = true) :
    Verified known (some (verify known)) := ⟨accepted, fun _ present => present, accepted⟩

theorem verified_implies_complete_acceptance (known actual) (verified : Verified known actual) :
    (verify known).accepted = true := by
  cases actual with
  | none => exact False.elim verified
  | some actual =>
    apply List.all_eq_true.mpr
    intro check present
    exact List.all_eq_true.mp verified.2.2 check (verified.2.1 check present)

structure Machine where
  associations : List Association
  consumed : List Key
  verifications : List (Key × Verification)
  deriving DecidableEq

structure Observation where
  actual : Option Association
  verification : Option Verification
  reportedVerified : Bool
  failure : Option Failure
  deriving DecidableEq

inductive Result where
  | unavailable (failure : Failure) (request : Request)
  | completed (known : Known) (observation : Observation)
  deriving DecidableEq

inductive Program where
  | checked | reverseChecks | repeatChecks | skip | nonceOnly | reportOnly | abortBefore | abortAfter | skipThenFail
  | omit (check : Check)
  deriving DecidableEq

def associate (machine : Machine) (known : Known) (verification : Option Verification)
    (report failAfter : Bool) : Machine × Result :=
  ({ machine with
      associations := machine.associations ++ [known.association]
      consumed := if verification.isSome then machine.consumed ++ [known.challengeKey] else machine.consumed },
    .completed known ⟨some known.association, verification, report,
      if failAfter then some .downstreamFailed else none⟩)

def perform (machine : Machine) (known : Known) (checks : List (Check × Bool)) (failAfter : Bool) : Machine × Result :=
  let actual := inspect checks
  let next := { machine with verifications := machine.verifications ++ [(known.challengeKey, actual)] }
  if actual.accepted then associate next known (some actual) true failAfter
  else (next, .completed known ⟨none, some actual, false,
    some (.verificationRejected ((checks.filter fun check => !check.2).map Prod.fst))⟩)

def evaluate (program : Program) (environment : Environment) (response : Option (Option Reply))
    (machine : Machine) (request : Request) : Machine × Result :=
  match admit environment response machine.consumed request with
  | .error failure => (machine, .unavailable failure request)
  | .ok known => match program with
    | .checked => perform machine known (fullChecks known) false
    | .reverseChecks => perform machine known (fullChecks known).reverse false
    | .repeatChecks => perform machine known (fullChecks known ++ fullChecks known) false
    | .skip => associate machine known none false false
    | .nonceOnly => perform machine known ((fullChecks known).filter fun check =>
        check.1 == .responsePresent || check.1 == .nonce) false
    | .reportOnly => associate machine known none true false
    | .abortBefore => (machine, .completed known ⟨none, none, false, some .abortedBeforeVerification⟩)
    | .abortAfter => perform machine known (fullChecks known) true
    | .skipThenFail => associate machine known none false true
    | .omit omitted => perform machine known ((fullChecks known).filter fun check => check.1 != omitted) false

inductive Summary where
  | unavailable (failure : Failure)
  | completed (associated : Bool) (checked : Option Bool) (reportedVerified : Bool) (failure : Option Failure)
  deriving DecidableEq

def summarize : Machine × Result → Summary
  | (_, .unavailable failure _) => .unavailable failure
  | (_, .completed _ observation) => .completed observation.actual.isSome
    (observation.verification.map Verification.accepted) observation.reportedVerified observation.failure

def execute (program : Program) (environment : Environment) (response : Option (Option Reply))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate program environment response machine request) history

end CWE.ExternalIdentityRuntime
