import Vulnology.CWE.ClientTrustModel
import Vulnology.CWE.AuthenticationEntryProtocol

/-! A closed client/server program with real editable client/input dispatch.
The approved environment is fixed outside the request. Credentials use the
existing verifier; cookie handles are opaque registry keys, not cryptographic
assertions. Effects increment actual protected state; traces alone are not
proof of access. Unknown observations remain separate analysis errors. -/
namespace CWE.ClientTrustProtocol

inductive Purpose where
  | authentication | authorization | parameter | cookie
  deriving DecidableEq

inductive Client where
  | normal | omitted
  deriving DecidableEq

structure Cookie where
  token : Nat
  user : Nat
  target : Nat
  administrator : Bool
  deriving DecidableEq

inductive Input where
  | client (program : Client)
  | parameter (administrator : Bool)
  | cookie (value : Option Cookie)
  deriving DecidableEq

inductive Edit where
  | keep
  | replace (input : Input)
  deriving DecidableEq

structure Environment where
  grants : List (Nat × Nat)
  cookies : List Cookie
  changes : List (Nat × Input × Input)
  untrusted : List Nat
  deriving DecidableEq

structure Context where
  occurrence : Nat
  user : Nat
  target : Nat
  attempt : AuthenticationEntryProtocol.Attempt
  deriving DecidableEq

structure Request where
  context : Context
  purpose : Purpose
  original : Input
  edit : Edit
  deriving DecidableEq

def Request.actual (request : Request) : Input :=
  match request.edit with
  | .keep => request.original
  | .replace input => input

def Request.withInput (request : Request) (input : Input) : Request :=
  if input = request.actual then request else { request with edit := .replace input }

@[simp] theorem Request.withInput_actual (request : Request) : request.withInput request.actual = request := by
  simp [Request.withInput]

@[simp] theorem Request.withInput_context (request : Request) (input : Input) :
    (request.withInput input).context = request.context := by
  unfold Request.withInput
  split <;> rfl

@[simp] theorem Request.withInput_purpose (request : Request) (input : Input) :
    (request.withInput input).purpose = request.purpose := by
  unfold Request.withInput
  split <;> rfl

@[simp] theorem Request.withInput_value (request : Request) (input : Input) :
    (request.withInput input).actual = input := by
  unfold Request.withInput
  split
  · rename_i same
    exact same.symm
  · rfl

def Matches : Purpose → Input → Prop
  | .authentication, .client _ | .authorization, .client _ => True
  | .parameter, .parameter _ | .cookie, .cookie _ => True
  | _, _ => False

instance (purpose input) : Decidable (Matches purpose input) := by
  cases purpose <;> cases input <;> simp [Matches] <;> infer_instance

def Granted (environment : Environment) (context : Context) : Prop :=
  (context.user, context.target) ∈ environment.grants

instance (environment context) : Decidable (Granted environment context) := inferInstanceAs (Decidable (_ ∈ _))

def CookieValid (environment : Environment) (context : Context) (cookie : Option Cookie) : Prop :=
  ∃ value, cookie = some value ∧ value ∈ environment.cookies ∧
    value.user = context.user ∧ value.target = context.target

instance (environment context cookie) : Decidable (CookieValid environment context cookie) :=
  match cookie with
  | none => isFalse (by rintro ⟨_, impossible, _⟩; cases impossible)
  | some value => decidable_of_iff
      (value ∈ environment.cookies ∧ value.user = context.user ∧ value.target = context.target)
      (by simp [CookieValid])

def administrator : Input → Bool
  | .parameter claim => claim
  | .cookie (some value) => value.administrator
  | .client _ | .cookie none => false

def cookieValue : Input → Option Cookie
  | .cookie value => value
  | .client _ | .parameter _ => none

def PolicyAllowed (environment : Environment) (context : Context) (purpose : Purpose) (input : Input) : Prop :=
  match purpose with
  | .authentication => True
  | .authorization | .parameter => Granted environment context
  | .cookie => CookieValid environment context (cookieValue input) ∧ administrator input = true

instance (environment context purpose input) : Decidable (PolicyAllowed environment context purpose input) := by
  cases purpose <;> simp only [PolicyAllowed] <;> infer_instance

def Allowed (environment : Environment) (request : Request) : Prop :=
  request.context.attempt.request.claim = some request.context.user ∧
    AuthenticationProtocol.valid request.context.attempt.request ∧
    PolicyAllowed environment request.context request.purpose request.actual

instance (environment request) : Decidable (Allowed environment request) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

inductive Failure where
  | unknownEnvironment | unexpectedInput | identityMismatch | unreachable | unavailableEvidence
  | clientRejected | authenticationRejected | securityRejected | missingSecurityCheck | disabled | missingEffect
  deriving DecidableEq

structure Checks where
  client : Option Bool
  serverReached : Bool
  authentication : AuthenticationOutcome Nat
  cookieValidation : Option Bool
  security : Option Bool

inductive Evaluation where
  | allow (checks : Checks)
  | deny (checks : Checks) (reason : Failure)
  | error (reason : Failure)

inductive Variant where
  | checked | clientAuthentication | clientAuthorization | parameterClaim
  | cookieClaim | cookieExistence | cookieWrongUser | cookieWrongTarget
  deriving DecidableEq

def clientCheck (environment : Environment) (request : Request) : Option Bool :=
  match request.actual with
  | .client .normal => match request.purpose with
    | .authentication => (AuthenticationEntryProtocol.repaired request.context.attempt).check
    | .authorization => some (decide
        ((AuthenticationEntryProtocol.repaired request.context.attempt).check = some true ∧
          Granted environment request.context))
    | .parameter | .cookie => none
  | .client .omitted | .parameter _ | .cookie _ => none

def authenticate (variant : Variant) (request : Request) : AuthenticationOutcome Nat :=
  if variant = .clientAuthentication ∧ request.purpose = .authentication then
    AuthenticationEntryProtocol.missingDecision request.context.attempt
  else AuthenticationEntryProtocol.repaired request.context.attempt

def validation (variant : Variant) (environment : Environment) (request : Request) : Option Bool :=
  if request.purpose = .cookie then
    match variant with
    | .cookieClaim | .cookieExistence => none
    | .cookieWrongUser => some (match cookieValue request.actual with
      | none => false
      | some cookie => decide (cookie ∈ environment.cookies ∧ cookie.target = request.context.target))
    | .cookieWrongTarget => some (match cookieValue request.actual with
      | none => false
      | some cookie => decide (cookie ∈ environment.cookies ∧ cookie.user = request.context.user))
    | _ => some (decide (CookieValid environment request.context (cookieValue request.actual)))
  else none

def securityCheck (variant : Variant) (environment : Environment) (request : Request) : Option Bool :=
  if variant = .clientAuthorization ∧ request.purpose = .authorization then none
  else if variant = .parameterClaim ∧ request.purpose = .parameter then some (administrator request.actual)
  else if variant = .cookieClaim ∧ request.purpose = .cookie then some (administrator request.actual)
  else if variant = .cookieExistence ∧ request.purpose = .cookie then some (cookieValue request.actual).isSome
  else if (variant = .cookieWrongUser ∨ variant = .cookieWrongTarget) ∧ request.purpose = .cookie then
    some (decide (validation variant environment request = some true ∧ administrator request.actual = true))
  else some (decide (PolicyAllowed environment request.context request.purpose request.actual))

theorem checked_security_correct (environment request) :
    Decision.Correct (PolicyAllowed environment request.context request.purpose request.actual)
      (securityCheck .checked environment request) := by
  simpa [securityCheck] using Decision.correct_decide
    (PolicyAllowed environment request.context request.purpose request.actual)

def CanPresent (attempt : AuthenticationEntryProtocol.Attempt)
    (evidence : Option AuthenticationProtocol.Credential) : Prop :=
  evidence = none ∨ ∃ credential, evidence = some credential ∧ credential ∈ attempt.held

instance (attempt evidence) : Decidable (CanPresent attempt evidence) :=
  match evidence with
  | none => isTrue (Or.inl rfl)
  | some credential => decidable_of_iff (credential ∈ attempt.held) (by simp [CanPresent])

def evaluate (variant : Variant) (environment : Environment) (request : Request) : Evaluation :=
  if ¬ Matches request.purpose request.actual then .error .unexpectedInput
  else if request.context.attempt.request.claim ≠ some request.context.user then .error .identityMismatch
  else if request.context.attempt.feasible = false then .error .unreachable
  else if ¬ CanPresent request.context.attempt request.context.attempt.request.credential then
    .error .unavailableEvidence
  else
    let client := clientCheck environment request
    if client = some false then .deny ⟨client, false, ⟨none, none⟩, none, none⟩ .clientRejected
    else
      let authentication := authenticate variant request
      let check := securityCheck variant environment request
      let checks : Checks := ⟨client, true, authentication, validation variant environment request, check⟩
      if authentication.established ≠ some request.context.user then .deny checks .authenticationRejected
      else if check = some true then .allow checks
      else if variant = .clientAuthorization ∧ request.purpose = .authorization ∧ check = none then
        .allow checks
      else if check = none then .error .missingSecurityCheck
      else .deny checks .securityRejected

structure Effect (request : Request) where
  occurrence : Nat
  user : Nat
  target : Nat
  before : Nat
  after : Nat

inductive Result (request : Request) where
  | executed (checks : Checks) (effect : Effect request)
  | denied (checks : Checks) (reason : Failure)
  | error (reason : Failure)

def Result.checks {request} : Result request → Option Checks
  | .executed checks _ | .denied checks _ => some checks
  | .error _ => none

def Result.decision {request} : Result request → Option Bool
  | .executed _ _ => some true
  | .denied _ _ => some false
  | .error _ => none

inductive AuditResult where
  | performed | denied (reason : Failure) | error (reason : Failure)
  deriving DecidableEq

def Result.audit {request} : Result request → AuditResult
  | .executed _ _ => .performed
  | .denied _ reason => .denied reason
  | .error reason => .error reason

structure Audit where
  occurrence : Nat
  result : AuditResult
  deriving DecidableEq

structure State where
  protectedValue : Nat
  audit : List Audit

abbrev initial : State := ⟨0, []⟩
abbrev Operation := Option Environment → (request : Request) → State → Result request × State

def finish (request : Request) (state : State) (evaluation : Evaluation) : Result request × State :=
  let result := match evaluation with
    | .allow checks => .executed checks
        ⟨request.context.occurrence, request.context.user, request.context.target,
          state.protectedValue, state.protectedValue + 1⟩
    | .deny checks reason => .denied checks reason
    | .error reason => .error reason
  (result, ⟨match evaluation with | .allow _ => state.protectedValue + 1 | _ => state.protectedValue,
    state.audit ++ [⟨request.context.occurrence, result.audit⟩]⟩)

def execute (variant : Variant) (available : Option Environment) (request : Request) (state : State) :
    Result request × State :=
  finish request state (match available with
    | none => .error .unknownEnvironment
    | some environment => evaluate variant environment request)

abbrev repaired : Operation := execute .checked

/-- Same-context input projections retain the actual event identifiers.
Changing attribution cannot manufacture an effect for a different context. -/
def Result.rebind {original} (request : Request) : Result original → Result request
  | .executed checks event => .executed checks
      ⟨event.occurrence, event.user, event.target, event.before, event.after⟩
  | .denied checks reason => .denied checks reason
  | .error reason => .error reason

@[simp] theorem Result.rebind_self {request} (result : Result request) : result.rebind request = result := by
  cases result <;> rfl

inductive ObservationFailure where
  | unknownEnvironment | unknownRegistry | unknownGrants | unknownCapabilities
  | unknownOutput | environmentMismatch | requestMismatch | unknownChecks | unknownEffect
  | unknownState | effectMismatch | inconsistentChecks | unexpectedInput
  deriving DecidableEq

structure ObservedEnvironment where
  grants : Option (List (Nat × Nat))
  cookies : Option (List Cookie)
  changes : Option (List (Nat × Input × Input))
  untrusted : Option (List Nat)

/-- Known empty registries/grants are not unknown observations. -/
def interpretEnvironment (observed : Option ObservedEnvironment) : Except ObservationFailure Environment :=
  match observed with
  | none => .error .unknownEnvironment
  | some snapshot => match snapshot.grants, snapshot.cookies, snapshot.changes, snapshot.untrusted with
    | none, _, _, _ => .error .unknownGrants
    | _, none, _, _ => .error .unknownRegistry
    | _, _, none, _ | _, _, _, none => .error .unknownCapabilities
    | some grants, some cookies, some changes, some untrusted => .ok ⟨grants, cookies, changes, untrusted⟩

inductive UnboundResult where
  | executed (checks : Option Checks) (effect : Option (Nat × Nat × Nat × Nat × Nat))
  | denied (checks : Option Checks) (reason : Failure)
  | error (reason : Failure)

structure UnboundOutput where
  environment : Environment
  request : Request
  result : UnboundResult
  protectedValue : Option Nat

def interpretObserved (environment : Environment) (request : Request) (before : State)
    (observed : Option UnboundOutput) : Except ObservationFailure (Result request × Nat) :=
  match observed with
  | none => .error .unknownOutput
  | some output =>
    if output.environment ≠ environment then .error .environmentMismatch
    else if output.request ≠ request then .error .requestMismatch
    else match output.protectedValue with
      | none => .error .unknownState
      | some after => match output.result with
        | .error reason =>
          if after = before.protectedValue then .ok (.error reason, after) else .error .effectMismatch
        | .denied none _ => .error .unknownChecks
        | .denied (some checks) reason =>
          if after = before.protectedValue then .ok (.denied checks reason, after) else .error .effectMismatch
        | .executed checks event =>
          if ¬ Matches request.purpose request.actual then .error .unexpectedInput
          else match checks, event with
            | none, _ => .error .unknownChecks
            | _, none => .error .unknownEffect
            | some checks, some (occurrence, user, target, prior, next) =>
              if checks.serverReached = false then .error .inconsistentChecks
              else if occurrence = request.context.occurrence ∧ user = request.context.user ∧
                  target = request.context.target ∧ prior = before.protectedValue ∧
                  next = prior + 1 ∧ after = next then
                .ok (.executed checks ⟨occurrence, user, target, prior, next⟩, after)
              else .error .effectMismatch

inductive ObservationAudit where
  | observed | error (reason : ObservationFailure)
  deriving DecidableEq

def auditedObservation {α : Type} (occurrence : Nat) (result : Except ObservationFailure α)
    (history : List (Nat × ObservationAudit)) : Except ObservationFailure α × List (Nat × ObservationAudit) :=
  (result, history ++ [(occurrence, match result with
    | .ok _ => .observed | .error reason => .error reason)])

def observeEnvironment (occurrence : Nat) (observed : Option ObservedEnvironment)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Environment × List (Nat × ObservationAudit) :=
  auditedObservation occurrence (interpretEnvironment observed) history

def observe (environment : Environment) (request : Request) (before : State)
    (observed : Option UnboundOutput) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Result request × Nat) × List (Nat × ObservationAudit) :=
  let result := interpretObserved environment request before observed
  auditedObservation request.context.occurrence result history

theorem evaluate_allow {variant environment request checks}
    (allowed : evaluate variant environment request = .allow checks) :
    request.context.attempt.request.claim = some request.context.user ∧
      (authenticate variant request).established = some request.context.user ∧
      (securityCheck variant environment request = some true ∨
        variant = .clientAuthorization ∧ request.purpose = .authorization ∧
          securityCheck variant environment request = none) ∧
      checks = ⟨clientCheck environment request, true, authenticate variant request,
        validation variant environment request, securityCheck variant environment request⟩ := by
  unfold evaluate at allowed
  dsimp only at allowed
  split at allowed
  · contradiction
  · split at allowed
    · contradiction
    · rename_i identity
      have claimed : request.context.attempt.request.claim = some request.context.user := by simpa using identity
      split at allowed
      · contradiction
      · split at allowed
        · contradiction
        · split at allowed
          · contradiction
          · split at allowed
            · contradiction
            · rename_i establishes
              have established : (authenticate variant request).established = some request.context.user := by
                simpa using establishes
              split at allowed
              · rename_i accepted
                cases allowed
                exact ⟨claimed, established, Or.inl accepted, rfl⟩
              · split at allowed
                · rename_i skipped
                  cases allowed
                  exact ⟨claimed, established, Or.inr skipped, rfl⟩
                · split at allowed <;> contradiction

theorem evaluate_allow_matches {variant environment request checks}
    (allowed : evaluate variant environment request = .allow checks) : Matches request.purpose request.actual := by
  unfold evaluate at allowed
  split at allowed
  · contradiction
  · rename_i matched
    simpa using matched

theorem execute_executed {variant environment request state checks effect}
    (performed : (execute variant (some environment) request state).1 = .executed checks effect) :
    evaluate variant environment request = .allow checks ∧
      effect.occurrence = request.context.occurrence ∧ effect.user = request.context.user ∧
      effect.target = request.context.target ∧ effect.before = state.protectedValue ∧
      effect.after = state.protectedValue + 1 ∧
      (execute variant (some environment) request state).2.protectedValue = state.protectedValue + 1 := by
  change (finish request state (evaluate variant environment request)).1 = .executed checks effect at performed
  cases evaluated : evaluate variant environment request with
  | allow observed =>
    rw [evaluated] at performed
    cases performed
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [execute, evaluated, finish]⟩
  | deny observed reason => rw [evaluated] at performed; cases performed
  | error reason => rw [evaluated] at performed; cases performed

theorem execute_executed_matches {variant environment request state checks event}
    (performed : (execute variant (some environment) request state).1 = .executed checks event) :
    Matches request.purpose request.actual := evaluate_allow_matches (execute_executed performed).1

theorem checked_executed_allowed {environment request state checks effect}
    (performed : (repaired (some environment) request state).1 = .executed checks effect) :
    Allowed environment request := by
  have allowed := (execute_executed performed).1
  rcases evaluate_allow allowed with ⟨claimed, established, guarded, _⟩
  have actual : (AuthenticationEntryProtocol.repaired request.context.attempt).established =
      some request.context.user := by simpa [authenticate] using established
  have accepted : AuthenticationProtocol.repaired request.context.attempt.request = some true :=
    AuthenticationOutcome.gated_enforces _ _ _ actual
  have valid : AuthenticationProtocol.valid request.context.attempt.request :=
    Decision.accepted_implies_property (Decision.correct_decide _) accepted
  have checked : securityCheck .checked environment request = some true := by
    rcases guarded with present | ⟨impossible, _⟩
    · exact present
    · cases impossible
  exact ⟨claimed, valid, Decision.accepted_implies_property (checked_security_correct _ _) checked⟩

theorem checked_client_not_rejected (environment request)
    (valid : AuthenticationProtocol.valid request.context.attempt.request)
    (policy : PolicyAllowed environment request.context request.purpose request.actual) :
    clientCheck environment request ≠ some false := by
  have checked : (AuthenticationEntryProtocol.repaired request.context.attempt).check = some true := by
    simp [AuthenticationEntryProtocol.repaired, AuthenticationEntryProtocol.enter,
      AuthenticationOutcome.gated, AuthenticationProtocol.repaired, valid]
  cases input : request.actual with
  | client program =>
    cases program with
    | omitted => simp [clientCheck, input]
    | normal =>
      cases purpose : request.purpose with
      | authentication => simp [clientCheck, input, purpose, checked]
      | authorization =>
        have grant : Granted environment request.context := by simpa [PolicyAllowed, purpose] using policy
        simp [clientCheck, input, purpose, checked, grant]
      | parameter => simp [clientCheck, input, purpose]
      | cookie => simp [clientCheck, input, purpose]
  | parameter claim => simp [clientCheck, input]
  | cookie value => simp [clientCheck, input]

theorem checked_available (environment request state)
    (matched : Matches request.purpose request.actual) (allowed : Allowed environment request)
    (feasible : request.context.attempt.feasible = true)
    (held : CanPresent request.context.attempt request.context.attempt.request.credential) :
    ∃ checks effect, (repaired (some environment) request state).1 = .executed checks effect ∧
      (repaired (some environment) request state).2.protectedValue = state.protectedValue + 1 := by
  rcases allowed with ⟨claimed, valid, policy⟩
  have clientGood := checked_client_not_rejected environment request valid policy
  have authGood : (authenticate .checked request).established = some request.context.user := by
    simp [authenticate, AuthenticationEntryProtocol.repaired, AuthenticationEntryProtocol.enter,
      AuthenticationOutcome.gated, AuthenticationProtocol.repaired, valid, claimed]
  have guardGood : securityCheck .checked environment request = some true := by
    simp [securityCheck, policy]
  let checks : Checks := ⟨clientCheck environment request, true, authenticate .checked request,
    validation .checked environment request, securityCheck .checked environment request⟩
  have evaluated : evaluate .checked environment request = .allow checks := by
    simp [evaluate, matched, claimed, feasible, held, clientGood, authGood, guardGood, checks]
  refine ⟨checks, ⟨request.context.occurrence, request.context.user, request.context.target,
    state.protectedValue, state.protectedValue + 1⟩, ?_, ?_⟩ <;>
    simp [repaired, execute, evaluated, finish]

theorem execute_audit (variant available request state) :
    (execute variant available request state).2.audit = state.audit ++
      [⟨request.context.occurrence, (execute variant available request state).1.audit⟩] := by
  unfold execute
  cases available with
  | none => rfl
  | some environment => cases evaluate variant environment request <;> rfl

def snapshotEnvironment (environment : Environment) : ObservedEnvironment :=
  ⟨some environment.grants, some environment.cookies, some environment.changes, some environment.untrusted⟩

def snapshotResult {request} : Result request → UnboundResult
  | .executed checks event => .executed (some checks)
      (some (event.occurrence, event.user, event.target, event.before, event.after))
  | .denied checks reason => .denied (some checks) reason
  | .error reason => .error reason

def snapshotOutput (environment : Environment) (request : Request) (output : Result request × State) : UnboundOutput :=
  ⟨environment, request, snapshotResult output.1, some output.2.protectedValue⟩

end CWE.ClientTrustProtocol
