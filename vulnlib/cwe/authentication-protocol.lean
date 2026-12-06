/-! An executable identity/context binding protocol. `verified` is the result
of the actual approved credential verifier, not a claimant-controlled field.
No cryptographic algorithm or signature unforgeability is asserted here. -/
namespace CWE.AuthenticationProtocol

structure Credential where
  issuer : Nat
  subject : Nat
  challenge : Nat
  verified : Bool
  deriving DecidableEq

structure Request where
  claim : Option Nat
  issuer : Nat
  challenge : Nat
  credential : Option Credential
  identityRequired : Bool
  costly : Bool
  deriving DecidableEq

abbrev Entry := Request → Nat → Option Bool × Bool

def supports (request : Request) (credential : Option Credential) (identity : Nat) : Prop :=
  ∃ proof, credential = some proof ∧ proof.issuer = request.issuer ∧ proof.subject = identity ∧
    proof.challenge = request.challenge ∧ proof.verified = true

def valid (request : Request) : Prop :=
  ∃ identity, request.claim = some identity ∧ supports request request.credential identity

instance (request : Request) : Decidable (valid request) :=
  match claimed : request.claim, presented : request.credential with
  | none, _ => isFalse (by rintro ⟨_, impossible, _⟩; rw [claimed] at impossible; cases impossible)
  | some identity, none => isFalse (by
      rintro ⟨_, _, proof, impossible, _⟩
      rw [presented] at impossible
      cases impossible)
  | some identity, some proof =>
      decidable_of_iff
        (proof.issuer = request.issuer ∧ proof.subject = identity ∧
          proof.challenge = request.challenge ∧ proof.verified = true)
        (by simp [valid, supports, claimed, presented])

def repaired (request : Request) : Option Bool := some (decide (valid request))

def checkedEntry (request : Request) : Option Bool × Bool :=
  let check := repaired request
  (check, check == some true)

def unchecked (_ : Request) : Option Bool := none

def blindlyAccept (_ : Request) : Option Bool := some true

def rejectAll (_ : Request) : Option Bool := some false

def subjectOnly (request : Request) : Option Bool :=
  some (match request.claim, request.credential with
    | some identity, some proof => proof.subject == identity
    | _, _ => false)

def omitChallenge (request : Request) : Option Bool :=
  some (match request.claim, request.credential with
    | some identity, some proof => decide
        (proof.issuer = request.issuer ∧ proof.subject = identity ∧ proof.verified = true)
    | _, _ => false)

end CWE.AuthenticationProtocol
