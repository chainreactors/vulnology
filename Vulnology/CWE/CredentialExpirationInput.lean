import Vulnology.Theories.CheckedInput

/-! Host-approved credential metadata and reference time. A key binds the
snapshot, credential slot and incarnation. Deadline units and boundary rules
are explicit: certificates may include notAfter, tokens may exclude it.
Known non-expiration is distinct from unknown metadata. Inspection of known
non-expiration requires no invented clock. -/
namespace CWE.CredentialExpirationInput

abbrev Key := Nat × (Nat × Nat)

inductive Kind where
  | key | certificate | password | confirmationCode | token | other
  deriving DecidableEq

inductive Boundary where
  | inclusive | exclusive
  deriving DecidableEq

inductive Expiration where
  | never
  | at (deadline : Nat) (boundary : Boundary)
  deriving DecidableEq

structure Record where
  kind : Kind
  expiration : Option Expiration
  deriving DecidableEq

structure Environment where
  registry : Option (List (Key × Record))
  now : Option Nat
  deriving DecidableEq

structure Request where
  occurrence : Nat
  snapshot : Nat
  credential : Option (Nat × Nat)
  deriving DecidableEq

inductive Failure where
  | missingCredential | unknownRegistry | missingCredentialRecord | ambiguousCredentialRecord
  | unknownExpiration | unknownClock
  deriving DecidableEq

inductive ExpirationContext where
  | never
  | bounded (deadline : Nat) (boundary : Boundary) (now : Nat)
  deriving DecidableEq

def ExpirationContext.Expired : ExpirationContext → Prop
  | .never => False
  | .bounded deadline .inclusive now => deadline < now
  | .bounded deadline .exclusive now => deadline ≤ now

instance (context : ExpirationContext) : Decidable context.Expired :=
  match context with
  | .never => inferInstanceAs (Decidable False)
  | .bounded deadline .inclusive now => inferInstanceAs (Decidable (deadline < now))
  | .bounded deadline .exclusive now => inferInstanceAs (Decidable (deadline ≤ now))

def ExpirationContext.withClock : ExpirationContext → Nat → ExpirationContext
  | .never, _ => .never
  | .bounded deadline boundary _, now => .bounded deadline boundary now

structure Known where
  key : Key
  record : Record
  context : ExpirationContext
  deriving DecidableEq

def admit (environment : Environment) (request : Request) : Except Failure Known := do
  let credential ← CheckedInput.require .missingCredential request.credential
  let registry ← CheckedInput.require .unknownRegistry environment.registry
  let key := (request.snapshot, credential)
  let record ← CheckedInput.lookupUnique .missingCredentialRecord .ambiguousCredentialRecord key registry
  let expiration ← CheckedInput.require .unknownExpiration record.expiration
  match expiration with
  | .never => pure ⟨key, record, .never⟩
  | .at deadline boundary =>
    let now ← CheckedInput.require .unknownClock environment.now
    pure ⟨key, record, .bounded deadline boundary now⟩

end CWE.CredentialExpirationInput
