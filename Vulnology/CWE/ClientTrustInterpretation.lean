import Vulnology.CWE.ClientTrustProtocol

/-! Source-bound interpretations of one real edited request. The immutable
context/environment and actual program output are shared by all projections.
The generic input map has one selected channel; user, target, credential,
occurrence and every other request component remain fixed outside that map. -/
namespace CWE.ClientTrustInterpretation

open ClientTrustProtocol

abbrev Values := Unit → Input

def run (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State)
    (values : Values) : Result request × ClientTrustProtocol.State :=
  let output := operation (some environment) (request.withInput (values ())) state
  (output.1.rebind request, output.2)

abbrev actual (request : Request) : Values := fun _ => request.actual

@[simp] theorem run_actual (operation environment request state) :
    run operation environment request state (actual request) = operation (some environment) request state := by
  unfold run actual
  rw [Request.withInput_actual]
  simp only [Result.rebind_self]

def effect (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State)
    (values : Values) : Prop :=
  ∃ checks event, (run operation environment request state values).1 = .executed checks event ∧
    event.occurrence = request.context.occurrence ∧ event.user = request.context.user ∧
    event.target = request.context.target ∧ event.before = state.protectedValue ∧
    event.after = state.protectedValue + 1 ∧
    (run operation environment request state values).2.protectedValue = state.protectedValue + 1

def security (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State) :
    UntrustedSecurityInput Unit Unit Input Nat where
  input := {
    inScope := fun _ => True
    reached := fun _ => (operation (some environment) request state).1.checks.isSome = true
    actual := fun _ => actual request
    feasible := fun _ values => Matches request.purpose (values ())
    check := fun _ values => (run operation environment request state values).1.decision
    canSupply := fun _ values => (∃ original,
      (request.context.attempt.actor, original, values ()) ∈ environment.changes) ∧
      request.context.attempt.feasible = true }
  required := fun _ => True
  actor := fun _ => request.context.attempt.actor
  untrusted := fun _ actor => actor ∈ environment.untrusted
  canModify := fun _ actor original changed => actor = request.context.attempt.actor ∧
    (actor, original (), changed ()) ∈ environment.changes ∧
      Matches request.purpose (original ()) ∧ Matches request.purpose (changed ())
  modified := fun _ actor original changed => actor = request.context.attempt.actor ∧
    original () = request.original ∧ changed () = request.actual ∧
    ∃ replacement, request.edit = .replace replacement ∧ replacement ≠ request.original
  permitted := fun _ values => Allowed environment (request.withInput (values ()))
  effect := fun _ values => effect operation environment request state values

def client (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State) :
    ClientTrust Unit Unit Input Nat where
  security := security operation environment request state
  protectsServer := fun _ => request.purpose = .authentication ∨ request.purpose = .authorization
  clientCode := fun _ _ => ∃ program, request.actual = .client program
  clientCheck := fun _ values => (run operation environment request state values).1.checks.bind Checks.client

def authentication (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State) :
    AuthenticationExecution Unit Nat (Option AuthenticationProtocol.Credential) Nat where
  authentication := {
    inScope := fun _ => True
    reached := fun _ => ∃ checks, (operation (some environment) request state).1.checks = some checks ∧
      checks.serverReached = true
    required := fun _ => True
    claimed := fun _ => request.context.attempt.request.claim
    evidence := fun _ => request.context.attempt.request.credential
    supports := fun _ => AuthenticationProtocol.supports request.context.attempt.request
    check := fun _ => (operation (some environment) request state).1.checks.bind
      (fun checks => checks.authentication.check) }
  actor := fun _ => request.context.attempt.actor
  legitimate := fun _ actor identity => actor = identity
  feasible := fun _ => request.context.attempt.feasible = true
  canPresent := fun _ actor evidence => actor = request.context.attempt.actor ∧
    CanPresent request.context.attempt evidence
  establishes := fun _ identity => ∃ checks, (operation (some environment) request state).1.checks = some checks ∧
    checks.serverReached = true ∧ checks.authentication.established = some identity

def clientAuthentication (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State) :
    ClientSideAuthentication Unit Unit Input Nat Nat (Option AuthenticationProtocol.Credential) where
  client := client operation environment request state
  authentication := authentication operation environment request state
  authenticates := fun _ => request.purpose = .authentication
  sameActor := fun _ => rfl

def cookie (operation : Operation) (environment : Environment) (request : Request) (state : ClientTrustProtocol.State) :
    CookieSecurityDecision Unit Unit Input Nat Cookie Nat Nat where
  security := security operation environment request state
  cookieField := fun _ _ => request.purpose = .cookie
  user := fun _ => request.context.user
  target := fun _ => request.context.target
  cookie := fun _ values => cookieValue (values ())
  validFor := fun _ presented user target => CookieValid environment
    { request.context with user := user, target := target } presented
  validation := fun _ values => (run operation environment request state values).1.checks.bind Checks.cookieValidation

theorem checked_effects_enforced (environment request state) :
    (security repaired environment request state).effect ()
      ((security repaired environment request state).input.actual ()) →
    (security repaired environment request state).permitted ()
      ((security repaired environment request state).input.actual ()) := by
  rintro ⟨checks, event, performed, _⟩
  have actualExecution : (repaired (some environment) request state).1 = .executed checks event := by
    simpa only [security, run_actual] using performed
  change Allowed environment (request.withInput request.actual)
  simpa only [Request.withInput_actual] using checked_executed_allowed actualExecution

theorem checked_no_807 (environment request state) :
    ¬ RelianceOnUntrustedInputs (security repaired environment request state) () :=
  protectedEffectsEnforced_excludes_untrustedInputBypass (checked_effects_enforced environment request state)

theorem checked_no_602 (environment request state) :
    ¬ ClientSideEnforcementOfServerSideSecurity (client repaired environment request state) () :=
  independentlyEnforcedServerProtection_excludes_clientSideEnforcement
    (checked_effects_enforced environment request state)

theorem checked_no_603 (environment request state) :
    ¬ UseOfClientSideAuthentication (clientAuthentication repaired environment request state) () := by
  rintro ⟨applies, _, _, ⟨field, original, bypassed, _⟩, _⟩
  exact checked_no_807 environment request state ⟨applies, field, original, bypassed.2.1⟩

theorem checked_no_784 (environment request state) :
    ¬ RelianceOnCookiesWithoutValidation (cookie repaired environment request state) () :=
  fun weak => checked_no_807 environment request state (cookieReliance_supplies_untrustedInputWitness weak)

end CWE.ClientTrustInterpretation
