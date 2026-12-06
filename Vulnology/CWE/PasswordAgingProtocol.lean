import Vulnology.Mod.PasswordAgingModel
import Vulnology.Theories.CheckedInputProperties
import Vulnology.CWE.ControlAuditRuntime

/-! A thin interpretation of approved effective configuration observations.
All Nat durations use the same explicitly declared fixture tick unit. The
host first resolves real source inheritance/override semantics; these tables
assert unique observations, not a replacement first/last-wins resolver.
Keys bind snapshot, subject, credential slot and credential incarnation.
Unknown fields are consumed only when needed. Known no period is not unknown;
unsupported markers are errors. No default limit, clock or password-change
execution is introduced. Only fully known arguments construct a core model. -/
namespace CWE.PasswordAgingProtocol

abbrev Key := Nat × (Nat × (Nat × Nat))

structure Request where
  occurrence : Nat
  snapshot : Nat
  subject : Nat
  credential : Nat
  incarnation : Nat
  deriving DecidableEq

def Request.key (request : Request) : Key :=
  (request.snapshot, request.subject, request.credential, request.incarnation)

inductive PeriodObservation where
  | absent
  | finite (ticks : Nat)
  | unsupported
  deriving DecidableEq

structure Observation where
  kind : Option CredentialKind
  mechanism : Option Bool
  period : Option PeriodObservation
  deriving DecidableEq

structure Criterion where
  maximum : Nat
  deriving DecidableEq

structure Environment where
  observations : Option (List (Key × Observation))
  criteria : Option (List (Key × Criterion))
  relevance : Option (List (Key × Bool))
  deriving DecidableEq

inductive Failure where
  | unknownObservations | missingObservation | ambiguousObservation
  | unknownKind | unknownMechanism | unknownPeriod | unsupportedPeriod
  | unknownCriteria | missingCriterion | ambiguousCriterion
  | unknownRelevance | missingRelevance | ambiguousRelevance
  deriving DecidableEq

def readBinding {Value : Type} (unknownTable missing ambiguous : Failure)
    (request : Request) (entries : Option (List (Key × Value))) : Except Failure Value := do
  let known ← CheckedInput.require unknownTable entries
  CheckedInput.lookupUnique missing ambiguous request.key known

theorem readBinding_success_exact {Value : Type}
    (unknownTable missing ambiguous : Failure) (request : Request)
    (entries : List (Key × Value)) (value : Value)
    (actual : readBinding unknownTable missing ambiguous request (some entries) = .ok value) :
    entries.filter (fun row => row.1 == request.key) = [(request.key, value)] ∧
      (request.key, value) ∈ entries := by
  exact CheckedInput.lookupUnique_success_exact actual

def observe (environment : Environment) (request : Request) : Except Failure Observation :=
  readBinding .unknownObservations .missingObservation .ambiguousObservation
    request environment.observations

def criterion (environment : Environment) (request : Request) : Except Failure Criterion :=
  readBinding .unknownCriteria .missingCriterion .ambiguousCriterion request environment.criteria

def relevant (environment : Environment) (request : Request) : Except Failure Bool :=
  readBinding .unknownRelevance .missingRelevance .ambiguousRelevance request environment.relevance

def missing (environment : Environment) (request : Request) : Except Failure Bool := do
  let observed ← observe environment request
  let kind ← CheckedInput.require .unknownKind observed.kind
  if kind = .password then
    let mechanism ← CheckedInput.require .unknownMechanism observed.mechanism
    pure (!mechanism)
  else
    pure false

def long (environment : Environment) (request : Request) : Except Failure Bool := do
  let observed ← observe environment request
  let kind ← CheckedInput.require .unknownKind observed.kind
  if kind = .password then
    let mechanism ← CheckedInput.require .unknownMechanism observed.mechanism
    if mechanism then
      let period ← CheckedInput.require .unknownPeriod observed.period
      match period with
      | .absent => pure false
      | .unsupported => .error .unsupportedPeriod
      | .finite ticks =>
          let bound ← criterion environment request
          pure (decide (bound.maximum < ticks))
    else
      pure false
  else
    pure false

inductive Query where
  | missing | long | relevantMissing | relevantLong
  deriving DecidableEq

def run (query : Query) (environment : Environment) (request : Request) : Except Failure Bool := do
  match query with
  | .missing => missing environment request
  | .long => long environment request
  | .relevantMissing =>
      let applicable ← relevant environment request
      if applicable then missing environment request else pure false
  | .relevantLong =>
      let applicable ← relevant environment request
      if applicable then long environment request else pure false

inductive Outcome where
  | classified (present : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Summary where
  query : Query
  outcome : Outcome
  deriving DecidableEq

abbrev Audit := AuditedEvaluation.Audit Summary

def summarize (query : Query) : Except Failure Bool → Summary
  | .ok present => ⟨query, .classified present⟩
  | .error reason => ⟨query, .error reason⟩

def execute (query : Query) (environment : Environment) (request : Request)
    (history : List Audit) : Except Failure Bool × List Audit :=
  AuditedEvaluation.record (summarize query) request.occurrence (run query environment request) history

/-- This interpretation requires fully supplied values. An unknown input is
never transformed into known absence, false, zero, or an invented period. -/
def modelWithCriterion (request : Request) (kind : CredentialKind) (mechanism : Bool)
    (period : Option Nat) (isLong : Nat → Prop) : PasswordAging Nat Nat (Nat × Nat) Nat where
  inScope context := context = request.snapshot
  subject _ := request.subject
  credential _ := (request.credential, request.incarnation)
  kind _ := kind
  mechanismInPlace context subject credential :=
    context = request.snapshot ∧ subject = request.subject ∧
      credential = (request.credential, request.incarnation) ∧ mechanism = true
  actualPeriod context subject credential ticks :=
    context = request.snapshot ∧ subject = request.subject ∧
      credential = (request.credential, request.incarnation) ∧ period = some ticks
  tooLong context subject credential ticks :=
    context = request.snapshot ∧ subject = request.subject ∧
      credential = (request.credential, request.incarnation) ∧ isLong ticks

def model (request : Request) (kind : CredentialKind) (mechanism : Bool)
    (period : Option Nat) (maximum : Nat) :=
  modelWithCriterion request kind mechanism period (maximum < ·)

theorem model_missing_iff (request : Request) (kind : CredentialKind) (mechanism : Bool)
    (period : Option Nat) (maximum : Nat) :
    NotUsingPasswordAging (model request kind mechanism period maximum) request.snapshot ↔
      kind = .password ∧ mechanism ≠ true := by
  simp [NotUsingPasswordAging, PasswordAging.PasswordContext, model, modelWithCriterion]

theorem model_long_iff (request : Request) (kind : CredentialKind) (mechanism : Bool)
    (period : Option Nat) (maximum : Nat) :
    LongPasswordAgingExpiration (model request kind mechanism period maximum) request.snapshot ↔
      kind = .password ∧ mechanism = true ∧ ∃ ticks, period = some ticks ∧ maximum < ticks := by
  simp [LongPasswordAgingExpiration, PasswordAging.PasswordContext, model, modelWithCriterion]

end CWE.PasswordAgingProtocol
