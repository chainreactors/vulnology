import Vulnology.CWE.PasswordRecoveryModel
import Vulnology.CWE.PasswordOperationProtocol
import Vulnology.CWE.CredentialAcquisitionProtocol
import Vulnology.Theories.TransitionSystem

/-! Separate forgotten-password entry point. Reference configuration and
verifier results are approved context. Each attempt appends a redacted audit
and a real reset-event verdict; successful resets are not failed logins.
Policy variants are implementations, never request-supplied security labels. -/
namespace CWE.PasswordRecoveryProtocol

open PasswordOperationProtocol

inductive AuthMode where | alternate | questionOnly | ignoreAlternate
  deriving DecidableEq
inductive RecipientMode where | registered | requested
  deriving DecidableEq
inductive RateMode where | enforce | unlimited
  deriving DecidableEq
inductive MaterialMode where | temporary | original
  deriving DecidableEq

structure Policy where
  authentication : AuthMode
  recipient : RecipientMode
  rate : RateMode
  material : MaterialMode
  deriving DecidableEq

abbrev repairedPolicy : Policy := ⟨.alternate, .registered, .enforce, .temporary⟩
abbrev questionPolicy : Policy := { repairedPolicy with authentication := .questionOnly }
abbrev wrongRecipientPolicy : Policy := { repairedPolicy with recipient := .requested }
abbrev unlimitedPolicy : Policy := { repairedPolicy with rate := .unlimited }
abbrev originalPolicy : Policy := { repairedPolicy with material := .original }
abbrev ignoredPolicy : Policy := { repairedPolicy with authentication := .ignoreAlternate }

structure Delivery where
  recipient : Nat
  kind : MaterialMode
  payload : Nat
  target : Nat
  deriving DecidableEq

structure VictimCapabilities where
  identity : Nat
  passwords : List Nat
  alternatives : List AuthenticationProtocol.Credential
  readableMailboxes : List Nat
  deriving DecidableEq

structure ActorCapabilities where
  actor : Nat
  evidence : List Evidence
  answers : List Nat
  deriving DecidableEq

structure Request where
  context : SettingContext
  evidence : Evidence
  forgotten : Bool
  question : Option CredentialAcquisitionProtocol.Context
  answer : Option Nat
  registered : Option Nat
  requestedRecipient : Option Nat
  replacement : Option Nat
  clock : Nat
  now : Nat
  limit : Option RecoveryLimit
  shortLimit : Bool
  events : List (RecoveryResetEvent Nat Nat)
  initialPassword : Option Nat
  messages : List Delivery
  victim : VictimCapabilities
  capabilities : List ActorCapabilities
  deriving DecidableEq

structure Prepared (request : Request) where
  current : Nat
  currentBound : request.context.current = some current
  recipient : Nat
  recipientBound : request.registered = some recipient
  limit : RecoveryLimit
  limitBound : request.limit = some limit
  positiveWidth : 0 < limit.width
  positiveBudget : 0 < limit.budget
  forward : request.clock ≤ request.now

def prepare (request : Request) : Except Failure (Prepared request) :=
  if request.forgotten = false then .error .wrongFlow
  else if request.context.feasible = false then .error .unreachable
  else match currentBound : request.context.current with
    | none => .error .missingCurrent
    | some current => match recipientBound : request.registered with
      | none => .error .missingRecipient
      | some recipient => match limitBound : request.limit with
        | none => .error .missingLimit
        | some limit =>
          if invalid : limit.width = 0 ∨ limit.budget = 0 then .error .invalidLimit
          else if regression : request.now < request.clock then .error .clockRegression
          else .ok ⟨current, currentBound, recipient, recipientBound, limit, limitBound,
            by omega, by omega, Nat.le_of_not_gt regression⟩

def authenticate (mode : AuthMode) (request : Request) : Except Failure (AuthenticationOutcome Nat) :=
  match mode with
  | .alternate => .ok (PasswordOperationProtocol.alternate request.context request.evidence)
  | .ignoreAlternate =>
    let outcome := PasswordOperationProtocol.alternate request.context request.evidence
    .ok { outcome with established := some request.context.identity }
  | .questionOnly => match request.question with
    | none => .error .missingQuestion
    | some question => .ok (AuthenticationOutcome.gated (some request.context.identity)
        (some (request.answer == some question.credential)))

structure Result where
  change : ChangeResult
  delivery : Option Delivery
  events : List (RecoveryResetEvent Nat Nat)
  deriving DecidableEq

def finish (request : Request) (change : ChangeResult) (delivery : Option Delivery) : Result :=
  ⟨change, delivery, request.events ++ [⟨request.context.identity, request.context.actor, request.now, decide change.Changed⟩]⟩

def fail (request : Request) (authentication : AuthenticationOutcome Nat) (reason : Failure) : Result :=
  finish request (rejected request.context authentication reason) none

def run (policy : Policy) (request : Request) : Result :=
  match prepare request with
  | .error reason => fail request ⟨none, none⟩ reason
  | .ok prepared => match authenticate policy.authentication request with
    | .error reason => fail request ⟨none, none⟩ reason
    | .ok authentication =>
      let count := recentRecoveryResets request.events request.context.identity request.context.actor request.now prepared.limit
      if policy.rate = .enforce ∧ prepared.limit.budget ≤ count then fail request authentication .rateBlocked
      else if authentication.check = none then fail request authentication .missingVerifier
      else if authentication.established ≠ some request.context.identity then fail request authentication .authenticationRejected
      else
        let recipient := match policy.recipient with
          | .registered => some prepared.recipient
          | .requested => request.requestedRecipient
        match recipient with
        | none => fail request authentication .missingRecipient
        | some recipient => match policy.material with
          | .original => finish request ⟨authentication, request.context.current, request.context.current, .unchanged⟩
              (some ⟨recipient, .original, prepared.current, request.context.identity⟩)
          | .temporary =>
            let change := apply request.context request.replacement authentication
            if change.Changed then match change.after with
              | none => fail request authentication .missingReplacement
              | some password => finish request change (some ⟨recipient, .temporary, password, request.context.identity⟩)
            else finish request change none

abbrev repaired : Request → Result := run repairedPolicy

/- Inputs the attacker can actually submit, independent of syntactic Lean
constructibility. These sets are approved capability observations. -/
def canSubmitWith (capabilities : List ActorCapabilities) (request : Request) : Bool :=
  capabilities.any fun capability => capability.actor == request.context.actor &&
    decide (request.evidence ∈ capability.evidence) &&
    request.answer.toList.all (fun answer => decide (answer ∈ capability.answers))

def canSubmit (request : Request) : Prop := canSubmitWith request.capabilities request = true

instance (request : Request) : Decidable (canSubmit request) := inferInstanceAs (Decidable (_ = _))

structure ServerState where
  target : Nat
  current : Option Nat
  clock : Nat
  events : List (RecoveryResetEvent Nat Nat)
  messages : List Delivery
  deriving DecidableEq

def stamp (environment : Request) (state : ServerState) (input : Request) : Request :=
  { environment with
    context := { environment.context with current := state.current, actor := input.context.actor }
    evidence := input.evidence
    answer := input.answer
    requestedRecipient := input.requestedRecipient
    replacement := input.replacement
    now := input.now
    clock := state.clock
    events := state.events
    messages := state.messages }

def advance (operation : Request → Result) (environment : Request) (state : ServerState) (request : Request) : ServerState :=
  let input := stamp environment state request
  let result := operation input
  ⟨state.target, result.change.after, max state.clock input.now, result.events,
    state.messages ++ result.delivery.toList⟩

def Step (operation : Request → Result) (environment : Request)
    (state : ServerState) (input : Request) (next : ServerState) : Prop :=
  state.target = environment.context.identity ∧ input.context.identity = state.target ∧
    environment.context.feasible = true ∧ canSubmitWith environment.capabilities (stamp environment state input) = true ∧
    next = advance operation environment state input

def initial (request : Request) : ServerState :=
  ⟨request.context.identity, request.initialPassword, 0, [], []⟩

def observedState (request : Request) : ServerState :=
  ⟨request.context.identity, request.context.current, request.clock, request.events, request.messages⟩

def executedHistory (operation : Request → Result) (request : Request) : Prop :=
  ∃ inputs, TransitionSystem.Runs (Step operation request) (initial request) inputs (observedState request)

def victimEvidence (request : Request) (messages : List Delivery) : List Evidence :=
  let recovered := messages.filterMap fun delivery =>
    if delivery.target = request.victim.identity ∧ delivery.recipient ∈ request.victim.readableMailboxes
    then some delivery.payload else none
  ((request.victim.passwords ++ recovered).map fun password => ⟨some password, none⟩) ++
    (request.victim.alternatives.map fun credential => ⟨none, some credential⟩)

def victimCanLogin (request : Request) (password : Option Nat) (messages : List Delivery) : Bool :=
  (victimEvidence request messages).any fun evidence =>
    (PasswordOperationProtocol.authenticate { request.context with current := password } evidence).established == some request.victim.identity

structure Audit where
  change : PasswordOperationProtocol.Audit
  moment : Nat
  delivery : Option (Nat × MaterialMode)
  deriving DecidableEq

def audit (request : Request) (result : Result) : Audit :=
  ⟨PasswordOperationProtocol.audit request.context result.change, request.now,
    result.delivery.map fun delivery => (delivery.recipient, delivery.kind)⟩

def execute (operation : Request → Result) (request : Request) (history : List Audit) : Result × List Audit :=
  let result := operation request
  (result, history ++ [audit request result])

def answerAcquisition (policy : Policy) : CredentialAcquisition Request Unit Nat CredentialAcquisitionProtocol.Plan where
  use := {
    inScope := fun _ => True
    reached := fun _ => True
    deployment := fun _ => ()
    credential := fun request => request.question.map (·.credential)
    kind := fun _ => .other
    purpose := fun _ => .inboundAuthentication
    uses := fun request answer => policy.authentication = .questionOnly ∧
      request.question.map (·.credential) = some answer
    potentiallyCritical := fun _ => True }
  method := CredentialAcquisitionProtocol.Plan.method
  feasible := fun request plan => ∃ context, request.question = some context ∧
    (CredentialAcquisitionProtocol.model).feasible context plan
  produces := fun request plan => request.question.bind fun context =>
    (CredentialAcquisitionProtocol.model).produces context plan
  attackerAuthorized := fun request _ => request.context.authorized = true

def settingFor (operation : Request → Result) : PasswordSetting Request Nat Evidence where
  authentication := {
    inScope := fun _ => True
    reached := fun _ => True
    required := fun _ => True
    claimed := fun request => some request.context.identity
    evidence := Request.evidence
    supports := fun request evidence identity => identity = request.context.identity ∧ alternateValid request.context evidence
    check := fun request => (operation request).change.authentication.check }
  target := fun request => request.context.identity
  feasible := fun request => request.context.feasible = true
  changed := fun request => (operation request).change.Changed

def admitted (result : Result) : Prop := result.change.Changed ∨ result.delivery.isSome = true

def modelFor (policy : Policy) (operation : Request → Result) : PasswordRecovery Request Nat Evidence Nat Nat Nat CredentialAcquisitionProtocol.Plan where
  setting := settingFor operation
  forgotten := fun request => request.forgotten = true
  withoutOriginal := fun _ => True
  answers := answerAcquisition policy
  questionAuthenticates := fun request answer => policy.authentication = .questionOnly ∧ request.answer = some answer ∧
    admitted (operation request) ∧ admitted (operation { request with evidence := ⟨none, none⟩ })
  questionFor := fun request => request.context.identity
  delivered := fun request address material => ∃ delivery,
    (operation request).delivery = some delivery ∧ delivery.recipient = address ∧ delivery.payload = material ∧
      delivery.target = request.context.identity
  recoveryMaterial := fun request identity material => identity = request.context.identity ∧
    (request.context.current = some material ∨
      ((operation request).change.Changed ∧ (operation request).change.after = some material))
  approvedRecipient := fun request identity address => identity = request.context.identity ∧ request.registered = some address
  original := fun request => request.context.current.map (fun credential => (request.context.identity, credential))
  actor := fun request => request.context.actor
  attacker := fun request => request.context.authorized = false
  canInitiate := canSubmit
  executedHistory := executedHistory operation
  events := fun request => (operation request).events
  now := Request.now
  limit := Request.limit
  short := fun request => request.shortLimit = true
  causallyDenied := fun request =>
    victimCanLogin request request.initialPassword [] = true ∧
    victimCanLogin request (operation request).change.after (request.messages ++ (operation request).delivery.toList) = false

abbrev setting (policy : Policy) := settingFor (run policy)
abbrev model (policy : Policy) := modelFor policy (run policy)

theorem reset_count_append (events : List (RecoveryResetEvent Nat Nat)) (target actor now : Nat)
    (limit : RecoveryLimit) (positive : 0 < limit.width) :
    recentRecoveryResets (events ++ [⟨target, actor, now, true⟩]) target actor now limit =
      recentRecoveryResets events target actor now limit + 1 := by
  have within : now < now + limit.width := by omega
  simp [recentRecoveryResets, List.countP_append, within]

structure RepairedProperties (request : Request) (result : Result) : Prop where
  authenticated : result.change.Changed → alternateValid request.context request.evidence
  recipient : ∀ delivery, result.delivery = some delivery → request.registered = some delivery.recipient
  fresh : ∀ delivery, result.delivery = some delivery → request.context.current ≠ some delivery.payload
  bounded : result.change.Changed → ∀ limit, request.limit = some limit →
    recentRecoveryResets result.events request.context.identity request.context.actor request.now limit ≤ limit.budget

theorem no_change_properties (request : Request) (change : ChangeResult) (unchanged : ¬ change.Changed) :
    RepairedProperties request (finish request change none) where
  authenticated := fun changed => (unchanged changed).elim
  recipient := by intro delivery impossible; cases impossible
  fresh := by intro delivery impossible; cases impossible
  bounded := fun changed => (unchanged changed).elim

theorem failed_properties (request : Request) (authentication : AuthenticationOutcome Nat) (reason : Failure) :
    RepairedProperties request (fail request authentication reason) :=
  no_change_properties request _ (by rintro ⟨impossible, _⟩; cases impossible)

theorem fresh_finish_properties (request : Request) (prepared : Prepared request)
    (authentication : AuthenticationOutcome Nat) (password : Nat)
    (verified : alternateValid request.context request.evidence)
    (allowed : recentRecoveryResets request.events request.context.identity request.context.actor request.now prepared.limit < prepared.limit.budget)
    (changed : (apply request.context request.replacement authentication).Changed)
    (afterBound : (apply request.context request.replacement authentication).after = some password) :
    RepairedProperties request (finish request (apply request.context request.replacement authentication)
      (some ⟨prepared.recipient, .temporary, password, request.context.identity⟩)) where
  authenticated := fun _ => verified
  recipient := by
    intro delivery sent
    cases sent
    exact prepared.recipientBound
  fresh := by
    intro delivery sent same
    cases sent
    apply changed.2
    rw [apply_before, afterBound, same]
  bounded := by
    intro _ limit bound
    have equal : prepared.limit = limit := Option.some.inj (prepared.limitBound.symm.trans bound)
    subst limit
    change recentRecoveryResets (request.events ++ [⟨request.context.identity, request.context.actor,
      request.now, decide (apply request.context request.replacement authentication).Changed⟩]) _ _ _ _ ≤ _
    rw [show decide (apply request.context request.replacement authentication).Changed = true from decide_eq_true changed]
    rw [reset_count_append _ _ _ _ _ prepared.positiveWidth]
    omega

theorem repaired_properties (request : Request) : RepairedProperties request (repaired request) := by
  unfold repaired run
  split
  · exact failed_properties _ _ _
  · rename_i prepared _
    simp only [repairedPolicy, authenticate]
    split
    · exact failed_properties _ _ _
    · rename_i allowed
      split
      · exact failed_properties _ _ _
      · split
        · exact failed_properties _ _ _
        · rename_i established
          split
          · rename_i changed
            split
            · exact failed_properties _ _ _
            · rename_i password afterBound
              apply fresh_finish_properties request prepared _ password
              · exact alternate_established_valid (Classical.byContradiction established)
              · exact Nat.lt_of_not_ge (fun bound => allowed ⟨trivial, bound⟩)
              · exact changed
              · exact afterBound
          · exact no_change_properties _ _ (by assumption)

theorem repaired_excludes_all (request) : ¬ WeakPasswordRecovery (model repairedPolicy) request := by
  have properties := repaired_properties request
  apply recovery_guards_exclude_weakness
  · intro changed
    exact ⟨rfl, rfl, properties.authenticated changed⟩
  · rintro ⟨_, _, ⟨impossible, _⟩, _⟩
    cases impossible
  · intro address material delivered _
    rcases delivered with ⟨delivery, sent, recipient, _, _⟩
    exact ⟨rfl, recipient ▸ properties.recipient delivery sent⟩
  · rintro ⟨_, _, _, changed, _, _, limit, bound, _, excessive⟩
    exact Nat.not_lt_of_ge (properties.bounded changed limit bound) excessive
  · intro address original bound delivered
    rcases delivered with ⟨delivery, sent, _, payload, _⟩
    apply properties.fresh delivery sent
    have same : request.context.current = some original := by
      simpa [modelFor] using congrArg (Option.map Prod.snd) bound
    exact same.trans (congrArg some payload.symm)

end CWE.PasswordRecoveryProtocol
