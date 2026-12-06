import Vulnology.CWE.SessionModel
import Vulnology.CWE.AuthenticationEntryProtocol

/-! A small server-side session machine. Session identity is an opaque
handle, not an asserted cryptographic token. Authentication reuses the existing
entry verifier. Approved clock/configuration snapshots and allocated handles
are supplied by the host. Audits retain no authentication or bearer material. -/
namespace CWE.SessionProtocol

structure Timeouts where
  inactivity : Option Nat
  absolute : Option Nat
  deriving DecidableEq

structure Bounds where
  inactivity : Nat
  absolute : Nat
  deriving DecidableEq

def Timeouts.value (settings : Timeouts) : SessionTimeoutKind → Option Nat
  | .inactivity => settings.inactivity
  | .absolute => settings.absolute

def Bounds.maximum (bounds : Bounds) : SessionTimeoutKind → Nat
  | .inactivity => bounds.inactivity
  | .absolute => bounds.absolute

def Within (configured : Option Nat) (maximum : Nat) : Prop :=
  ∃ value, configured = some value ∧ value ≤ maximum

instance (configured maximum) : Decidable (Within configured maximum) :=
  match configured with
  | none => isFalse (by rintro ⟨_, impossible, _⟩; cases impossible)
  | some value => decidable_of_iff (value ≤ maximum) (by simp [Within])

def Approved (timeouts : Timeouts) (bounds : Bounds) : Prop :=
  Within timeouts.inactivity bounds.inactivity ∧ Within timeouts.absolute bounds.absolute

instance (timeouts bounds) : Decidable (Approved timeouts bounds) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem approved_for_kind {timeouts bounds} (approved : Approved timeouts bounds) (kind : SessionTimeoutKind) :
    Within (timeouts.value kind) (bounds.maximum kind) := by
  cases kind
  · exact approved.1
  · exact approved.2

structure Session where
  id : Nat
  identity : Nat
  created : Nat
  lastActivity : Nat
  timeouts : Timeouts
  active : Bool
  deriving DecidableEq

def TimeoutReached (configured : Option Nat) (base now : Nat) : Prop :=
  ∃ value, configured = some value ∧ base + value ≤ now

instance (configured base now) : Decidable (TimeoutReached configured base now) :=
  match configured with
  | none => isFalse (by rintro ⟨_, impossible, _⟩; cases impossible)
  | some value => decidable_of_iff (base + value ≤ now) (by simp [TimeoutReached])

def Session.Expired (session : Session) (now : Nat) : Prop :=
  TimeoutReached session.timeouts.inactivity session.lastActivity now ∨
    TimeoutReached session.timeouts.absolute session.created now

instance (session now) : Decidable (Session.Expired session now) :=
  inferInstanceAs (Decidable (_ ∨ _))

inductive Command where
  | access | tick | logout | revoke
  deriving DecidableEq

structure Action where
  session : Nat
  moment : Nat
  command : Command
  deriving DecidableEq

def Session.Required (session : Session) (action : Action) : Prop :=
  action.session = session.id ∧
    (action.command = .logout ∨ action.command = .revoke ∨ session.Expired action.moment)

instance (session action) : Decidable (Session.Required session action) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

structure Login where
  session : Nat
  moment : Nat
  attempt : AuthenticationEntryProtocol.Attempt
  timeouts : Timeouts
  bounds : Bounds
  deriving DecidableEq

inductive Failure where
  | timeoutPolicy | sessionExists | authenticationRejected | unknownSession
  | clockRegression | invalidSnapshot
  deriving DecidableEq

inductive Verdict where
  | created | accessed | denied | terminated | kept
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  session : Nat
  moment : Nat
  verdict : Verdict
  deriving DecidableEq

structure State where
  clock : Nat
  current : Option Session
  authentication : AuthenticationOutcome Nat
  protectedValue : Nat
  audit : List Audit
  deriving DecidableEq

abbrev initial : State := ⟨0, none, ⟨none, none⟩, 0, []⟩

def record (state : State) (session moment : Nat) (verdict : Verdict) : State :=
  { state with clock := max state.clock moment, audit := ⟨session, moment, verdict⟩ :: state.audit }

inductive CreationMode where
  | checked | unchecked
  deriving DecidableEq

def establishWith (mode : CreationMode) (state : State) (login : Login) : State :=
  if login.moment < state.clock then record state login.session login.moment (.error .clockRegression)
  else if state.current.isSome then record state login.session login.moment (.error .sessionExists)
  else if mode = .checked ∧ ¬ Approved login.timeouts login.bounds then
    record state login.session login.moment (.error .timeoutPolicy)
  else
    let authentication := AuthenticationEntryProtocol.repaired login.attempt
    match authentication.established with
    | none => record { state with authentication := authentication } login.session login.moment (.error .authenticationRejected)
    | some identity => record { state with
        authentication := authentication
        current := some ⟨login.session, identity, login.moment, login.moment, login.timeouts, true⟩ }
        login.session login.moment .created

abbrev establish : State → Login → State := establishWith .checked
abbrev uncheckedEstablish : State → Login → State := establishWith .unchecked

theorem establish_created {state login}
    (created : (establish state login).audit.head? = some ⟨login.session, login.moment, .created⟩) :
    Approved login.timeouts login.bounds ∧ ∃ identity,
      (establish state login).current =
        some ⟨login.session, identity, login.moment, login.moment, login.timeouts, true⟩ := by
  unfold establish establishWith at created ⊢
  split at created
  · simp [record] at created
  · rename_i forward
    split at created
    · simp [record] at created
    · rename_i absent
      split at created
      · simp [record] at created
      · rename_i acceptable
        have approved : Approved login.timeouts login.bounds := by simpa using acceptable
        cases authenticated : (AuthenticationEntryProtocol.repaired login.attempt).established with
        | none => simp [authenticated, record] at created
        | some identity =>
          refine ⟨approved, identity, ?_⟩
          simp [forward, absent, approved, authenticated, record]

inductive RuntimeMode where
  | checked | ignoreTimeout | clientOnlyLogout | ignoreActive
  deriving DecidableEq

def handleWith (mode : RuntimeMode) (state : State) (action : Action) : State :=
  if action.moment < state.clock then record state action.session action.moment (.error .clockRegression)
  else match state.current with
    | none => record state action.session action.moment (.error .unknownSession)
    | some session =>
      if action.session ≠ session.id then record state action.session action.moment (.error .unknownSession)
      else if ¬ (session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock) then
        record state action.session action.moment (.error .invalidSnapshot)
      else
        let expires := mode ≠ .ignoreTimeout ∧ session.Expired action.moment
        let explicit := action.command = .revoke ∨ (action.command = .logout ∧ mode ≠ .clientOnlyLogout)
        let current := if expires ∨ explicit then { session with active := false } else session
        match action.command with
        | .access =>
          if current.active = true ∨ mode = .ignoreActive then
            record { state with
              current := some { current with lastActivity := action.moment }
              protectedValue := state.protectedValue + 1 } action.session action.moment .accessed
          else record { state with current := some current } action.session action.moment .denied
        | .tick | .logout | .revoke =>
          record { state with current := some current } action.session action.moment
            (if current.active then .kept else .terminated)

abbrev handle : State → Action → State := handleWith .checked
abbrev ignoreTimeout : State → Action → State := handleWith .ignoreTimeout
abbrev clientOnlyLogout : State → Action → State := handleWith .clientOnlyLogout
abbrev ignoreActive : State → Action → State := handleWith .ignoreActive

/-- Invalidation is about actual future protected use, not an inactive flag or
removal of a client-side token. Reauthentication/creation is a separate event. -/
abbrev NoReadmission (operate : State → Action → State) (state : State) (session : Nat) : Prop :=
  ∀ moment, state.clock ≤ moment →
    (operate state ⟨session, moment, .access⟩).protectedValue = state.protectedValue

theorem inactive_no_readmission (state : State) (session : Session)
    (current : state.current = some session) (inactive : session.active = false) :
    NoReadmission handle state session.id := by
  intro moment ordered
  simp only [handle, handleWith]
  split
  · rfl
  · rw [current]
    simp only [ne_eq, not_true_eq_false, if_false]
    split
    · rfl
    · by_cases expired : session.Expired moment <;>
        simp [expired, inactive, record]

theorem handle_required_terminates (state : State) (session : Session) (action : Action)
    (current : state.current = some session) (ordered : state.clock ≤ action.moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (required : session.Required action) :
    (handle state action).current = some { session with active := false } := by
  rcases required with ⟨same, trigger⟩
  have forward : ¬ action.moment < state.clock := Nat.not_lt.mpr ordered
  simp only [handle, handleWith, forward, if_false, current, same, ne_eq, not_true_eq_false]
  simp only [snapshot, not_true_eq_false, if_false]
  cases command : action.command <;> by_cases expired : session.Expired action.moment <;>
    simp_all [record]

inductive Event where
  | login (request : Login)
  | action (request : Action)
  deriving DecidableEq

def Event.session : Event → Nat
  | .login request => request.session
  | .action request => request.session

def dispatch (create : State → Login → State) (operate : State → Action → State) (state : State) : Event → State
  | .login request => create state request
  | .action request => operate state request

abbrev Step (create : State → Login → State) (operate : State → Action → State)
    (state : State) (event : Event) (next : State) : Prop := next = dispatch create operate state event

/-- External analysis failures cannot be passed as actual machine states.
Known configured absence remains a Timeouts field inside an approved State. -/
inductive ObservationFailure where
  | unknownState | unknownConfiguration | unknownActivity | wrongSession | inconsistentClock
  deriving DecidableEq

structure ObservedSession where
  id : Nat
  identity : Nat
  created : Nat
  lastActivity : Nat
  timeouts : Option Timeouts
  active : Option Bool
  deriving DecidableEq

structure ObservedState where
  clock : Nat
  current : Option ObservedSession
  authentication : AuthenticationOutcome Nat
  protectedValue : Nat
  audit : List Audit
  deriving DecidableEq

def snapshot (state : State) : ObservedState :=
  ⟨state.clock, state.current.map (fun session =>
    ⟨session.id, session.identity, session.created, session.lastActivity, some session.timeouts, some session.active⟩),
    state.authentication, state.protectedValue, state.audit⟩

def interpretObserved (expected : Nat) (observed : Option ObservedState) : Except ObservationFailure State :=
  match observed with
  | none => .error .unknownState
  | some state => match state.current with
    | none => .error .wrongSession
    | some session =>
      if session.id ≠ expected then .error .wrongSession
      else match session.timeouts, session.active with
        | none, _ => .error .unknownConfiguration
        | _, none => .error .unknownActivity
        | some timeouts, some active =>
          if session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock then
            .ok ⟨state.clock, some ⟨session.id, session.identity, session.created,
              session.lastActivity, timeouts, active⟩, state.authentication, state.protectedValue, state.audit⟩
          else .error .inconsistentClock

def observe (expected : Nat) (observed : Option ObservedState) (history : List (Nat × ObservationFailure)) :
    Except ObservationFailure State × List (Nat × ObservationFailure) :=
  let result := interpretObserved expected observed
  (result, match result with | .ok _ => history | .error reason => history ++ [(expected, reason)])

end CWE.SessionProtocol
