import Vulnology.CWE.SessionIdentifierModel
import Vulnology.CWE.SessionProtocol

/-! The authoritative bearer-identifier table wraps the existing session
machine. It never reimplements authentication, expiry, activity or revocation.
Host-approved authority, fresh material and clock snapshots are not request
trust flags. Audit rows retain handles and authority, never bearer material. -/
namespace CWE.SessionIdentifierProtocol

abbrev CoreState := SessionProtocol.State

structure Authority where
  issuer : Nat
  scope : Nat
  deriving DecidableEq

structure Identifier where
  authority : Authority
  value : Nat
  deriving DecidableEq

structure Alias where
  identifier : Identifier
  session : Nat
  deriving DecidableEq

def resolve : List Alias → Identifier → Option Nat
  | [], _ => none
  | alias :: rest, identifier => if alias.identifier = identifier then some alias.session else resolve rest identifier

/-- Retire ALL server aliases of this exact issuer/scope/value. -/
def retire : List Alias → Identifier → List Alias
  | [], _ => []
  | alias :: rest, identifier =>
    if alias.identifier = identifier then retire rest identifier else alias :: retire rest identifier

theorem resolve_retire_same (aliases identifier) : resolve (retire aliases identifier) identifier = none := by
  induction aliases with
  | nil => rfl
  | cons alias rest induction =>
    by_cases same : alias.identifier = identifier <;> simp [retire, resolve, same, induction]

/-- Existing aliases must not acquire authentication merely because their
stale logical handle equals the newly allocated authenticated handle. -/
def retireSession : List Alias → Nat → List Alias
  | [], _ => []
  | alias :: rest, session =>
    if alias.session = session then retireSession rest session else alias :: retireSession rest session

theorem retired_handle_cannot_resolve (aliases session old identifier) :
    resolve (retire (retireSession aliases session) old) identifier ≠ some session := by
  induction aliases with
  | nil => simp [retireSession, retire, resolve]
  | cons alias rest induction =>
    by_cases sameSession : alias.session = session
    · rw [retireSession, if_pos sameSession]
      exact induction
    · by_cases sameOld : alias.identifier = old
      · rw [retireSession, if_neg sameSession, retire, if_pos sameOld]
        exact induction
      · by_cases sameIdentifier : alias.identifier = identifier
        · rw [retireSession, if_neg sameSession, retire, if_neg sameOld, resolve, if_pos sameIdentifier]
          exact fun same => sameSession (Option.some.inj same)
        · rw [retireSession, if_neg sameSession, retire, if_neg sameOld, resolve, if_neg sameIdentifier]
          exact induction

structure Environment where
  authority : Authority
  fresh : Option Identifier
  deriving DecidableEq

structure Association where
  identifier : Identifier
  actor : Nat
  moment : Nat
  occurrence : Nat
  source : Nat
  deriving DecidableEq

structure Creation where
  login : SessionProtocol.Login
  occurrence : Nat
  source : Nat
  deriving DecidableEq

structure Use where
  identifier : Option Identifier
  actor : Nat
  moment : Nat
  occurrence : Nat
  source : Nat
  deriving DecidableEq

inductive Failure where
  | missingAssociation | missingFreshIdentifier | reusedFreshIdentifier
  | missingIdentifier | wrongAuthority | unknownIdentifier | clockRegression
  | sessionFailure (reason : SessionProtocol.Failure)
  | inconsistentSessionResult
  deriving DecidableEq

inductive Verdict where
  | associated | authenticated | accessed | denied
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  actor : Nat
  occurrence : Nat
  moment : Nat
  authority : Authority
  verdict : Verdict
  deriving DecidableEq

structure State where
  core : CoreState
  selected : Option Association
  aliases : List Alias
  client : Option Identifier
  audit : List Audit
  deriving DecidableEq

abbrev initial : State := ⟨SessionProtocol.initial, none, [], none, []⟩

def record (state : State) (actor occurrence moment : Nat) (authority : Authority) (verdict : Verdict) : State :=
  { state with audit := ⟨actor, occurrence, moment, authority, verdict⟩ :: state.audit }

def associate (environment : Environment) (state : State) (request : Association) : State :=
  if request.moment < state.core.clock then
    record state request.actor request.occurrence request.moment environment.authority (.error .clockRegression)
  else if request.identifier.authority ≠ environment.authority then
    record state request.actor request.occurrence request.moment environment.authority (.error .wrongAuthority)
  else record { state with
    core := { state.core with clock := request.moment }, selected := some request, client := some request.identifier }
    request.actor request.occurrence request.moment environment.authority .associated

inductive Mode where
  | rotate | reuse | clientOnlyRotation
  deriving DecidableEq

def completeWith (mode : Mode) (environment : Environment) (state : State) (request : Creation) : State :=
  let actor := request.login.attempt.actor
  let failure := fun reason => record state actor request.occurrence request.login.moment environment.authority (.error reason)
  match state.selected with
  | none => failure .missingAssociation
  | some selection =>
    if selection.identifier.authority ≠ environment.authority then failure .wrongAuthority
    else if selection.actor ≠ actor then failure .inconsistentSessionResult
    else
      let finish := fun fresh =>
        let core := SessionProtocol.establish state.core request.login
        match core.audit.head? with
        | some ⟨_, _, .created⟩ =>
          let aliases := match mode with
            | .rotate => ⟨fresh, request.login.session⟩ ::
                retire (retireSession state.aliases request.login.session) selection.identifier
            | .reuse => ⟨selection.identifier, request.login.session⟩ :: state.aliases
            | .clientOnlyRotation =>
              ⟨fresh, request.login.session⟩ :: ⟨selection.identifier, request.login.session⟩ :: state.aliases
          record { state with core := core, aliases := aliases, client := some fresh }
            actor request.occurrence request.login.moment environment.authority .authenticated
        | some ⟨_, _, .error reason⟩ =>
          record { state with core := core } actor request.occurrence request.login.moment environment.authority
            (.error (.sessionFailure reason))
        | _ => record { state with core := core } actor request.occurrence request.login.moment environment.authority
            (.error .inconsistentSessionResult)
      match mode with
      | .reuse => finish selection.identifier
      | .rotate | .clientOnlyRotation => match environment.fresh with
        | none => failure .missingFreshIdentifier
        | some fresh =>
          if fresh.authority ≠ environment.authority then failure .wrongAuthority
          else if fresh = selection.identifier then failure .reusedFreshIdentifier
          else finish fresh

abbrev complete : Environment → State → Creation → State := completeWith .rotate
abbrev reuse : Environment → State → Creation → State := completeWith .reuse
abbrev clientOnlyRotation : Environment → State → Creation → State := completeWith .clientOnlyRotation

def serve (environment : Environment) (state : State) (request : Use) : State :=
  let failure := fun reason => record state request.actor request.occurrence request.moment environment.authority (.error reason)
  if request.moment < state.core.clock then failure .clockRegression
  else match request.identifier with
  | none => failure .missingIdentifier
  | some identifier =>
    if identifier.authority ≠ environment.authority then failure .wrongAuthority
    else match resolve state.aliases identifier with
    | none => failure .unknownIdentifier
    | some session =>
      let core := SessionProtocol.handle state.core ⟨session, request.moment, .access⟩
      let verdict := match core.audit.head? with
        | some ⟨_, _, .accessed⟩ => .accessed
        | some ⟨_, _, .denied⟩ => .denied
        | some ⟨_, _, .error reason⟩ => .error (.sessionFailure reason)
        | _ => .error .inconsistentSessionResult
      record { state with core := core } request.actor request.occurrence request.moment environment.authority verdict

/-- A presentation of this OLD identifier at any approved later time, from
this resulting snapshot, cannot change protected state. Subsequent explicit
creation or table rewrites are separate operations. This is server-side
behavior, independent of the client's cookie. -/
abbrev NoReadmissionWith (operate : Environment → State → Use → State)
    (environment : Environment) (state : State) (identifier : Identifier) : Prop :=
  ∀ request : Use, request.identifier = some identifier → state.core.clock ≤ request.moment →
    (operate environment state request).core.protectedValue = state.core.protectedValue

abbrev NoReadmission := NoReadmissionWith serve

theorem unresolved_no_readmission (environment state identifier)
    (unresolved : resolve state.aliases identifier = none) : NoReadmission environment state identifier := by
  intro request same ordered
  simp only [serve, same]
  split
  · rfl
  · split
    · rfl
    · simp [unresolved, record]

theorem core_no_readmission (environment state identifier session)
    (resolved : resolve state.aliases identifier = some session)
    (terminated : SessionProtocol.NoReadmission SessionProtocol.handle state.core session) :
    NoReadmission environment state identifier := by
  intro request same ordered
  simp only [serve, same]
  split
  · rfl
  · split
    · rfl
    · simp only [resolved]
      exact terminated request.moment ordered

theorem complete_retires (environment state request selection)
    (selected : state.selected = some selection) :
    resolve (complete environment state request).aliases selection.identifier = none ∨
      (complete environment state request).aliases = state.aliases := by
  simp only [complete, completeWith, selected]
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · cases fresh : environment.fresh with
      | none => exact Or.inr rfl
      | some replacement =>
        simp only [fresh]
        split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · rename_i different
            cases result : (SessionProtocol.establish state.core request.login).audit.head? with
            | none => exact Or.inr rfl
            | some row =>
              cases row with
              | mk session moment verdict =>
                cases verdict <;> try exact Or.inr rfl
                exact Or.inl (by simp [record, resolve, different, resolve_retire_same])

theorem complete_no_old_readmission (environment state request selection)
    (selected : state.selected = some selection)
    (unresolved : resolve state.aliases selection.identifier = none) :
    NoReadmission environment (complete environment state request) selection.identifier := by
  apply unresolved_no_readmission
  rcases complete_retires environment state request selection selected with retired | unchanged
  · exact retired
  · rw [unchanged]
    exact unresolved

end CWE.SessionIdentifierProtocol
