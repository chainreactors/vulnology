import Vulnology.Theories.CheckedInput

/-! Cache identity binds snapshot, slot and incarnation. Calendar tokens are
resolved by a host-approved per-entry calendar table; they are not guessed as
epoch ticks. Absolute times and period origins share one approved tick unit.
The concrete policy is an inclusive acceptable expiration window, not a
universal duration or a restriction on the generic Class contract. -/
namespace CWE.CacheExpirationInput

abbrev Key := Nat × (Nat × Nat)

inductive Expiration where
  | date (token : Nat)
  | time (instant : Nat)
  | period (ticks : Nat)
  deriving DecidableEq

inductive Configuration where
  | absent
  | specified (expiration : Expiration)
  deriving DecidableEq

structure Entry where
  supported : Option Bool
  configuration : Option Configuration
  origin : Option Nat
  value : Nat
  deriving DecidableEq

structure ExpirationPolicy where
  earliest : Nat
  latest : Nat
  deriving DecidableEq

structure Environment where
  policies : Option (List (Key × ExpirationPolicy))
  calendar : Option (List ((Key × Nat) × Nat))
  now : Option Nat
  deriving DecidableEq

inductive Operation where
  | inspect | read
  deriving DecidableEq

structure Request where
  occurrence : Nat
  snapshot : Nat
  entry : Nat × Nat
  operation : Operation
  deriving DecidableEq

inductive Failure where
  | missingEntry | ambiguousEntry | unknownSupport | unknownConfiguration
  | unknownPolicies | missingPolicy | ambiguousPolicy | invalidPolicy
  | unknownCalendar | missingDate | ambiguousDate | unknownOrigin | unknownClock
  deriving DecidableEq

def resolve (environment : Environment) (key : Key) (entry : Entry) : Configuration → Except Failure (Option Nat)
  | .absent => .ok none
  | .specified (.time instant) => .ok (some instant)
  | .specified (.date token) => do
    let calendar ← CheckedInput.require .unknownCalendar environment.calendar
    let instant ← CheckedInput.lookupUnique .missingDate .ambiguousDate (key, token) calendar
    pure (some instant)
  | .specified (.period ticks) => do
    let origin ← CheckedInput.require .unknownOrigin entry.origin
    pure (some (origin + ticks))

structure Known where
  key : Key
  entry : Entry
  supported : Bool
  configuration : Configuration
  deadline : Option Nat
  policy : ExpirationPolicy
  validPolicy : policy.earliest ≤ policy.latest
  deriving DecidableEq

def Known.Sufficient (known : Known) : Prop :=
  match known.deadline with
  | none => False
  | some deadline => known.policy.earliest ≤ deadline ∧ deadline ≤ known.policy.latest

instance (known : Known) : Decidable known.Sufficient := by
  unfold Known.Sufficient
  cases known.deadline <;> infer_instance

def admit (environment : Environment) (entries : List (Key × Entry)) (request : Request) : Except Failure Known := do
  let key := (request.snapshot, request.entry)
  let entry ← CheckedInput.lookupUnique .missingEntry .ambiguousEntry key entries
  let supported ← CheckedInput.require .unknownSupport entry.supported
  let configuration ← CheckedInput.require .unknownConfiguration entry.configuration
  let policies ← CheckedInput.require .unknownPolicies environment.policies
  let policy ← CheckedInput.lookupUnique .missingPolicy .ambiguousPolicy key policies
  if valid : policy.earliest ≤ policy.latest then
    let deadline ← resolve environment key entry configuration
    pure ⟨key, entry, supported, configuration, deadline, policy, valid⟩
  else .error .invalidPolicy

end CWE.CacheExpirationInput
