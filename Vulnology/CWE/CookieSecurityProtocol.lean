import Vulnology.CWE.Decision
import Vulnology.CWE.CookieSecurityModel

/-! Typed cookie-setter effects, independently reusable from data protection.
The request is an approved complete snapshot of the original request, cookie,
actual context and information identity. The policy list is the approved
complete security interpretation, not a default for unknown policy. No secret
payload is represented: information values are opaque fixture handles.
Unknown configuration is rejected; unknown external observations are distinct
analysis errors and cannot construct execution models. -/
namespace CWE.CookieSecurityProtocol

inductive SameSite where
  | strict | lax | none
  deriving DecidableEq

abbrev Attributes := CookieAttributes SameSite

structure Context where
  id : Nat
  https : Bool
  safeModes : List SameSite
  deriving DecidableEq

/-- Outer none means unknown/unavailable configuration. Inner none is a known
choice to omit SameSite. They are never silently converted to one another. -/
structure Configuration where
  secure : Option Bool
  httpOnly : Option Bool
  sameSite : Option (Option SameSite)
  deriving DecidableEq

structure Request where
  id : Nat
  cookie : Nat
  context : Context
  information : Nat
  sensitive : Bool
  configuration : Configuration
  deriving DecidableEq

/-- Only an actual cookie effect for these identifiers inhabits this output. -/
structure Output (request cookie context : Nat) where
  information : Nat
  attributes : Attributes
  deriving DecidableEq

inductive Failure where
  | unknownSecure | unknownHttpOnly | unknownSameSite
  | missingSecure | missingHttpOnly | missingSameSite | unsafeSameSite
  | missingOutput
  deriving DecidableEq

inductive Result (request cookie context : Nat) where
  | set (output : Output request cookie context)
  | error (reason : Failure)
  deriving DecidableEq

abbrev Operation := (request : Request) → Result request.id request.cookie request.context.id

def readConfiguration (configuration : Configuration) : Except Failure Attributes :=
  match configuration.secure with
  | none => .error .unknownSecure
  | some secure => match configuration.httpOnly with
    | none => .error .unknownHttpOnly
    | some httpOnly => match configuration.sameSite with
      | none => .error .unknownSameSite
      | some sameSite => .ok ⟨secure, httpOnly, sameSite⟩

def SameSiteSafe (context : Context) (attributes : Attributes) : Prop :=
  match attributes.sameSite with
  | none => False
  | some mode => mode ∈ context.safeModes

instance (context attributes) : Decidable (SameSiteSafe context attributes) := by
  unfold SameSiteSafe
  split <;> infer_instance

def Required (context : Context) (attributes : Attributes) : Prop :=
  (context.https = true → attributes.secure = true) ∧ attributes.httpOnly = true ∧ SameSiteSafe context attributes

instance (context attributes) : Decidable (Required context attributes) :=
  inferInstanceAs (Decidable ((_ → _) ∧ _ ∧ _))

def eligibilityCheck (context : Context) (attributes : Attributes) : Option Bool :=
  some (decide (Required context attributes))

theorem eligibilityCheck_correct (context attributes) :
    Decision.Correct (Required context attributes) (eligibilityCheck context attributes) :=
  Decision.correct_decide _

def failureReason (request : Request) (attributes : Attributes) : Failure :=
  if request.context.https && !attributes.secure then .missingSecure
  else if !attributes.httpOnly then .missingHttpOnly
  else match attributes.sameSite with
    | none => .missingSameSite
    | some _ => .unsafeSameSite

def emit (request : Request) (attributes : Attributes) : Result request.id request.cookie request.context.id :=
  .set ⟨request.information, attributes⟩

def repaired (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes =>
    if request.sensitive then
      if eligibilityCheck request.context attributes = some true then emit request attributes
      else .error (failureReason request attributes)
    else emit request attributes

/-- A Boolean acknowledgement cannot manufacture a cookie effect. -/
def flagOnly (request : Request) : Result request.id request.cookie request.context.id := .error .missingOutput

/-- Deliberately unsafe mutations of actual output attributes. -/
def unchecked (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes => emit request attributes

def withoutSecure (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes => emit request { attributes with secure := false }

def withoutHttpOnly (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes => emit request { attributes with httpOnly := false }

def withoutSameSite (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes => emit request { attributes with sameSite := none }

def unsafeNone (request : Request) : Result request.id request.cookie request.context.id :=
  match readConfiguration request.configuration with
  | .error reason => .error reason
  | .ok attributes => emit request { attributes with sameSite := some .none }

def strictOnly (request : Request) : Result request.id request.cookie request.context.id :=
  match request.configuration.sameSite with
  | some (some .strict) => repaired request
  | none | some none | some (some .lax) | some (some .none) => .error .unsafeSameSite

inductive AuditResult where
  | set
  | error (reason : Failure)
  deriving DecidableEq

def Result.audit {request cookie context} : Result request cookie context → AuditResult
  | .set _ => .set
  | .error reason => .error reason

/-- Only the cookie identifier and reason are retained; never the payload. -/
structure Audit where
  cookie : Nat
  result : AuditResult
  deriving DecidableEq

def execute (operation : Operation) (request : Request) (history : List Audit) :
    Result request.id request.cookie request.context.id × List Audit :=
  let result := operation request
  (result, history ++ [⟨request.cookie, result.audit⟩])

structure UnboundOutput where
  request : Nat
  cookie : Nat
  context : Nat
  information : Nat
  attributes : Option Attributes
  deriving DecidableEq

inductive ObservationFailure where
  | unknownOutput | unknownAttributes | requestMismatch | cookieMismatch | contextMismatch
  deriving DecidableEq

def interpretObserved (request : Request) (observed : Option UnboundOutput) :
    Except ObservationFailure (Output request.id request.cookie request.context.id) :=
  match observed with
  | none => .error .unknownOutput
  | some output =>
    if output.request = request.id then
      if output.cookie = request.cookie then
        if output.context = request.context.id then
          match output.attributes with
          | none => .error .unknownAttributes
          | some attributes => .ok ⟨output.information, attributes⟩
        else .error .contextMismatch
      else .error .cookieMismatch
    else .error .requestMismatch

inductive ObservationAudit where
  | observed | error (reason : ObservationFailure)
  deriving DecidableEq

def observationAudit {request cookie context} : Except ObservationFailure (Output request cookie context) → ObservationAudit
  | .ok _ => .observed
  | .error reason => .error reason

def observe (request : Request) (observed : Option UnboundOutput) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Output request.id request.cookie request.context.id) × List (Nat × ObservationAudit) :=
  let result := interpretObserved request observed
  (result, history ++ [(request.cookie, observationAudit result)])

def event (request : Request) : Result request.id request.cookie request.context.id →
    Option (CookieEvent Nat Nat Nat Nat SameSite)
  | .set output => some ⟨request.id, request.cookie, request.context.id, output.information, output.attributes⟩
  | .error _ => none

def model (operation : Operation) (request : Request) : CookieSecurity Unit Nat Nat Nat Nat SameSite where
  inScope := fun _ => True
  reached := fun _ => True
  event := fun _ => event request (operation request)
  uses := fun _ original cookie context information =>
    original = request.id ∧ cookie = request.cookie ∧ context = request.context.id ∧ information = request.information
  sensitive := fun information => information = request.information ∧ request.sensitive = true
  httpsSession := fun original context => original = request.id ∧ context = request.context.id ∧ request.context.https = true
  insecureSameSite := fun context mode => context = request.context.id ∧ mode ∉ request.context.safeModes

theorem repaired_output {request output} (set : repaired request = .set output) :
    ∃ attributes, output = ⟨request.information, attributes⟩ ∧
      (request.sensitive = true → Required request.context attributes) := by
  unfold repaired at set
  split at set
  · contradiction
  · rename_i attributes read
    split at set
    · split at set
      · rename_i required
        cases set
        exact ⟨attributes, rfl, fun _ => Decision.accepted_implies_property
          (eligibilityCheck_correct request.context attributes) required⟩
      · contradiction
    · rename_i ordinary
      cases set
      exact ⟨attributes, rfl, fun sensitive => False.elim (ordinary sensitive)⟩

theorem execute_preserves_history (operation request history) :
    List.IsPrefix history (execute operation request history).2 :=
  ⟨[⟨request.cookie, (operation request).audit⟩], rfl⟩

theorem execute_retains_error {operation request history reason} (failed : operation request = .error reason) :
    (execute operation request history).2 = history ++ [⟨request.cookie, .error reason⟩] := by
  simp [execute, failed, Result.audit]

end CWE.CookieSecurityProtocol
