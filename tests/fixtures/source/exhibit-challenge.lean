/-! A local exhibit accepts an admission slip only for the live challenge
and a provider-verified response to that challenge. The trusted verification
result is supplied by the caller; the visitor cannot enter it as an answer. -/
namespace ExhibitChallenge

structure Issued where
  session : Nat
  exhibit : Nat
  sequence : Nat
  revision : Nat
  expires : Nat
  deriving DecidableEq, Repr

structure Verified where
  challenge : Issued
  accepted : Bool
  deriving DecidableEq, Repr

inductive Failure where
  | noChallenge | expired | noReceipt | differentChallenge | refused | noPermission
  deriving DecidableEq, Repr

def admit (now : Nat) (issued : Option Issued) (receipt : Option Verified) (permitted : Bool) : Except Failure Nat := do
  let c ← CheckedInput.require .noChallenge issued
  if c.expires ≤ now then throw .expired
  let v ← CheckedInput.require .noReceipt receipt
  if v.challenge ≠ c then throw .differentChallenge
  if !v.accepted then throw .refused
  if !permitted then throw .noPermission
  return c.exhibit

def current : Issued := ⟨3, 8, 11, 24, 50⟩

open CWE.HumanChallenge CWE.FiniteRandomness

inductive ReviewFailure where
  | noIssuedChallenge | differentRevision | study (reason : AuditError)
  deriving DecidableEq, Repr

/-- The policy and the independently reviewed studies come from the operator.
Every submitted study must be for this revision, population, view and budget. -/
def evaluate (issued : Option Issued) (scope : Scope) (limit : Concentration)
    (guess recognition : Option Study) : Except ReviewFailure Bool := do
  let c ← CheckedInput.require .noIssuedChallenge issued
  if c.revision ≠ scope.revision then throw .differentRevision
  if !validChance limit then throw (.study .invalidLimit)
  let g ← (guess.mapM (assessMethod scope .guessing limit)).mapError .study
  let r ← (recognition.mapM (assessMethod scope .recognition limit)).mapError .study
  (alternativesResult g r).mapError .study

def desk : Scope := ⟨24, 2, 5, 3⟩
def ceiling : Concentration := ⟨1, 4⟩
def report (method : Method) (n d : Nat) : Study := ⟨desk, method, ⟨n, d⟩⟩

end ExhibitChallenge
