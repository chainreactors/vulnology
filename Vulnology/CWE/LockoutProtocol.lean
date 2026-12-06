import Vulnology.Mod.LockoutModel
import Vulnology.CWE.AuthenticationProtocol

/-! A typed account request projects into the existing attempt protocol. The
account used as the restriction key is exactly the authentication claim; actor
identity is separate. The retained history stores no credential or payload. -/
namespace CWE.LockoutProtocol

open AuthenticationAttemptProtocol

abbrev History := AuthenticationAttemptProtocol.State

structure Request where
  actor : Nat
  account : Nat
  moment : Nat
  issuer : Nat
  challenge : Nat
  credential : Option AuthenticationProtocol.Credential
  deriving DecidableEq

def Request.authentication (request : Request) : AuthenticationProtocol.Request :=
  ⟨some request.account, request.issuer, request.challenge, request.credential, true, false⟩

def Request.attempt (request : Request) : AuthenticationAttemptProtocol.Request Request :=
  ⟨request.account, request.moment, request⟩

def verify (request : Request) : Option Bool := AuthenticationProtocol.repaired request.authentication

abbrev authentic (request : Request) : Prop := AuthenticationProtocol.valid request.authentication

def run (policy : Policy) (state : History) (request : Request) : History :=
  repaired policy verify state request.attempt

abbrev Step (policy : Policy) (state : History) (request : Request) (next : History) : Prop :=
  next = run policy state request

/-- A limit can be too low for availability and too high for brute-force
protection. Both sides and the short-window width are independently approved. -/
abbrev Acceptable (width easyLimit bruteForceLimit : Nat) (policy : Policy) : Prop :=
  0 < width ∧ policy.width = width ∧ easyLimit < policy.budget ∧ policy.budget ≤ bruteForceLimit

theorem run_preserves_restriction (policy : Policy) (state : History) (request : Request)
    (safe : Safe policy state) : Safe policy (run policy state request) :=
  repaired_preserves policy verify state request.attempt safe

theorem all_finite_traces_restricted (policy : Policy) {trace final}
    (executed : TransitionSystem.Runs (Step policy) initial trace final) : Safe policy final := by
  apply TransitionSystem.invariant (safe := Safe policy) _ (initial_safe policy) executed
  intro state request next move safe
  subst next
  exact run_preserves_restriction policy state request safe

theorem history_length (policy : Policy) {state final trace}
    (executed : TransitionSystem.Runs (Step policy) state trace final) :
    final.events.length = state.events.length + trace.length := by
  induction executed with
  | nil => simp
  | @cons state next final request trace move _ ih =>
    subst next
    simpa [run, repaired, record, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

def replay (policy : Policy) (state : History) (trace : List Request) : History :=
  trace.foldl (run policy) state

theorem replay_runs (policy : Policy) (state : History) (trace : List Request) :
    TransitionSystem.Runs (Step policy) state trace (replay policy state trace) := by
  induction trace generalizing state with
  | nil => exact .nil _
  | cons request rest ih => exact .cons rfl (ih (run policy state request))

theorem history_clock_bound (policy : Policy) {state final trace}
    (executed : TransitionSystem.Runs (Step policy) state trace final)
    (moment : Nat) (start : state.clock ≤ moment)
    (before : ∀ request ∈ trace, request.moment ≤ moment) : final.clock ≤ moment := by
  induction executed with
  | nil => exact start
  | @cons state next final request trace move _ ih =>
    subst next
    apply ih
    · have head := before request List.mem_cons_self
      change max state.clock request.moment ≤ moment
      omega
    · intro request member
      exact before request (List.mem_cons_of_mem _ member)

theorem count_le_history (policy : Policy) (state : History) (account moment : Nat) :
    count policy state.events account moment ≤ state.events.length := by
  exact List.countP_le_length

/-- For every finite affordable trace, a valid credential remains usable when
the approved threshold exceeds that trace's cost. Failed guesses are still
bounded by the old protocol's invariant, including on longer attack traces. -/
theorem easy_trace_legitimate_available (policy : Policy) (easyLimit : Nat)
    {trace final} (executed : TransitionSystem.Runs (Step policy) initial trace final)
    (cheap : trace.length ≤ easyLimit) (threshold : easyLimit < policy.budget)
    (width : 0 < policy.width) (request : Request) (ordered : final.clock ≤ request.moment)
    (valid : authentic request) :
    (run policy final request).events.head? = some ⟨request.account, request.moment, .succeeded⟩ := by
  have length : final.events.length = trace.length := by simpa [initial] using history_length policy executed
  have under : count policy final.events request.account request.moment < policy.budget := by
    have bounded := count_le_history policy final request.account request.moment
    omega
  have validPolicy : ¬ (policy.width = 0 ∨ policy.budget = 0) := by omega
  have noRegression : ¬ request.moment < final.clock := Nat.not_lt.mpr ordered
  have unblocked : ¬ policy.budget ≤ count policy final.events request.account request.moment := Nat.not_le.mpr under
  have supported : AuthenticationProtocol.valid request.authentication := valid
  simp [run, repaired, record, verdict, validPolicy, Request.attempt, noRegression, unblocked,
    verify, AuthenticationProtocol.repaired, supported]

theorem all_history_retained (policy : Policy) (state : History) (request : Request) :
    (run policy state request).events.tail = state.events := rfl

end CWE.LockoutProtocol
