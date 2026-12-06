import Vulnology.Theories.CheckedInput

/-! Approved issuance records and lifetime policy. Keys bind snapshot, slot
and incarnation. All timestamps and durations share the host-approved unit.
Original issuance is retained even on reliance; current time is irrelevant
to the correct lifetime calculation. Unknown is outside the Lifetime type. -/
namespace CWE.CredentialLifetimeInput

abbrev Key := Nat × (Nat × Nat)

inductive Lifetime where
  | never
  | finite (issued expires : Nat)
  deriving DecidableEq

inductive Operation where
  | generate | rely | receive
  deriving DecidableEq

structure Request where
  occurrence : Nat
  snapshot : Nat
  credential : Nat × Nat
  operation : Operation
  deriving DecidableEq

structure Environment where
  lifetimes : Option (List (Key × Option Lifetime))
  maxima : Option (List (Key × Nat))
  now : Option Nat
  deriving DecidableEq

inductive Failure where
  | unknownLifetimes | missingLifetime | ambiguousLifetime | unknownLifetime
  | invertedInterval | unknownMaxima | missingMaximum | ambiguousMaximum | unknownClock
  deriving DecidableEq

inductive LifetimeContext where
  | never
  | bounded (issued expires maximum : Nat)
  deriving DecidableEq

def LifetimeContext.lifetime : LifetimeContext → Lifetime
  | .never => .never
  | .bounded issued expires _ => .finite issued expires

def LifetimeContext.period : LifetimeContext → Option Nat
  | .never => none
  | .bounded issued expires _ => some (expires - issued)

def LifetimeContext.TooLong : LifetimeContext → Nat → Prop
  | .never, _ => False
  | .bounded _ _ maximum, period => maximum < period

def LifetimeContext.Violates : LifetimeContext → Prop
  | .never => True
  | .bounded issued expires maximum => maximum < expires - issued

instance (context : LifetimeContext) : Decidable context.Violates :=
  match context with
  | .never => inferInstanceAs (Decidable True)
  | .bounded issued expires maximum => inferInstanceAs (Decidable (maximum < expires - issued))

structure Known where
  key : Key
  context : LifetimeContext
  deriving DecidableEq

def admit (environment : Environment) (request : Request) : Except Failure Known := do
  let lifetimes ← CheckedInput.require .unknownLifetimes environment.lifetimes
  let key := (request.snapshot, request.credential)
  let observed ← CheckedInput.lookupUnique .missingLifetime .ambiguousLifetime key lifetimes
  let lifetime ← CheckedInput.require .unknownLifetime observed
  match lifetime with
  | .never => pure ⟨key, .never⟩
  | .finite issued expires =>
    if expires < issued then .error .invertedInterval else
      let maxima ← CheckedInput.require .unknownMaxima environment.maxima
      let maximum ← CheckedInput.lookupUnique .missingMaximum .ambiguousMaximum key maxima
      pure ⟨key, .bounded issued expires maximum⟩

end CWE.CredentialLifetimeInput
