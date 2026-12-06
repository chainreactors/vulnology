import Vulnology.CWE.RaceCWE367
import Vulnology.CWE.RaceExecution

/-! A bounded logical-designation language, with real predicate checks and
ticket-bound use. A path-like designation can be rebound to another object;
the independent numeric check uses the object's current positive balance.
Errors halt and retain the failing event, exact partial state and audit.
This is not a filesystem implementation or a native-language parser. -/
namespace CWE.CheckUseRuntime

inductive Designation where | primary | secondary deriving DecidableEq
inductive ObjectId where | first | second deriving DecidableEq
inductive Domain where | user | privileged deriving DecidableEq
inductive Mode where | unchecked | rechecked | atomicOnly deriving DecidableEq
inductive Policy where | ownedByUser | positiveBalance deriving DecidableEq
structure Object where
  owner : Domain
  balance : Nat
  deriving DecidableEq
structure Ticket where
  occurrence : Nat
  designation : Designation
  policy : Policy
  deriving DecidableEq
inductive Event where
  | check (designation : Designation) (policy : Policy)
  | use (designation : Designation)
  | recheckUse (designation : Designation)
  | atomicCheckUse (designation : Designation) (policy : Policy)
  | rebind (designation : Designation) (target : ObjectId)
  | balance (target : ObjectId) (value : Nat)
  | owner (target : ObjectId) (domain : Domain)
  | unsupported (opcode : Nat)
  deriving DecidableEq
inductive Failure where
  | checkRejected | missingCheck | ticketMismatch | staleCheck | unsupportedPrimitive
  deriving DecidableEq
inductive Status where | advanced | error (reason : Failure) deriving DecidableEq
structure Use where
  designation : Designation
  target : ObjectId
  ticket : Option Ticket
  deriving DecidableEq
structure Machine where
  primary : ObjectId
  secondary : ObjectId
  first : Object
  second : Object
  ticket : Option Ticket
  uses : List Use
  clock : Nat
  trace : List (Nat × Event × Status)
  failure : Option Failure
  deriving DecidableEq

def Machine.resolve (state : Machine) : Designation → ObjectId
  | .primary => state.primary | .secondary => state.secondary
def Machine.object (state : Machine) : ObjectId → Object
  | .first => state.first | .second => state.second
def Machine.bind (state : Machine) (designation : Designation) (target : ObjectId) : Machine :=
  match designation with
  | .primary => { state with primary := target }
  | .secondary => { state with secondary := target }
def Machine.setObject (state : Machine) (target : ObjectId) (object : Object) : Machine :=
  match target with
  | .first => { state with first := object }
  | .second => { state with second := object }

def allowed (state : Machine) (designation : Designation) : Policy → Prop
  | .ownedByUser => (state.object (state.resolve designation)).owner = .user
  | .positiveBalance => 0 < (state.object (state.resolve designation)).balance
instance (state designation policy) : Decidable (allowed state designation policy) := by
  cases policy <;> unfold allowed <;> infer_instance

def conclusion (state : Machine) (designation : Designation) (ticket : Ticket) : Prop :=
  ticket.designation = designation ∧ allowed state designation ticket.policy
instance (state designation ticket) : Decidable (conclusion state designation ticket) := by
  unfold conclusion
  infer_instance

def record (before after : Machine) (event : Event) (status : Status) : Machine :=
  { after with
    clock := before.clock + 1
    trace := before.trace ++ [(before.clock, event, status)]
    failure := match status with | .advanced => none | .error reason => some reason }

def activeStep (mode : Mode) (state : Machine) (event : Event) : Machine :=
  let success (after : Machine) := record state after event .advanced
  let reject (reason : Failure) := record state state event (.error reason)
  let commit (ticket : Option Ticket) (designation : Designation) :=
    success { state with uses := state.uses ++ [⟨designation, state.resolve designation, ticket⟩] }
  match event with
  | .unsupported _ => reject .unsupportedPrimitive
  | .check designation policy =>
    if mode = .atomicOnly then reject .unsupportedPrimitive
    else if allowed state designation policy then
      success { state with ticket := some ⟨state.clock, designation, policy⟩ }
    else reject .checkRejected
  | .use designation | .recheckUse designation =>
    if mode = .atomicOnly then reject .unsupportedPrimitive
    else match state.ticket with
    | none => reject .missingCheck
    | some ticket =>
      if ticket.designation ≠ designation then reject .ticketMismatch
      else if (event = .recheckUse designation ∨ mode = .rechecked) ∧ ¬ allowed state designation ticket.policy then reject .staleCheck
      else commit (some ticket) designation
  | .atomicCheckUse designation policy =>
    if allowed state designation policy then commit none designation else reject .checkRejected
  | .rebind designation target => success (state.bind designation target)
  | .balance target value => success (state.setObject target { state.object target with balance := value })
  | .owner target domain => success (state.setObject target { state.object target with owner := domain })

def step (mode : Mode) (state : Machine) (event : Event) : Machine :=
  match state.failure with | some _ => state | none => activeStep mode state event
abbrev Step (mode : Mode) := RaceExecution.Step (step mode)
abbrev execute (mode : Mode) := RaceExecution.execute (step mode)
abbrev perform (mode : Mode) := RaceExecution.perform (step mode) Machine.failure

abbrev interpretation (mode : Mode) : CheckedResourceUse Machine Event Designation Ticket where
  step := Step mode
  inScope := fun _ => True
  checks := fun before event after designation ticket =>
    before.failure = none ∧ event = .check designation ticket.policy ∧
    ticket = ⟨before.clock, designation, ticket.policy⟩ ∧
    allowed before designation ticket.policy ∧ after.ticket = some ticket ∧ after.failure = none
  conclusionHolds := conclusion
  reliesOn := fun before event after designation ticket =>
    before.failure = none ∧ before.ticket = some ticket ∧ ticket.designation = designation ∧
    (event = .use designation ∨ event = .recheckUse designation) ∧
    after.failure = none ∧
    after.uses = before.uses ++ [⟨designation, before.resolve designation, some ticket⟩]

theorem failed_step_preserves_actual_state (mode state event reason) (halted : state.failure = some reason) :
    step mode state event = state := by simp [step, halted]

theorem active_step_preserves_history (mode state event) :
    ∃ suffix, (activeStep mode state event).trace = state.trace ++ suffix := by
  cases event <;> simp only [activeStep]
  all_goals repeat' first | exact ⟨_, rfl⟩ | split

theorem step_preserves_history (mode state event) :
    ∃ suffix, (step mode state event).trace = state.trace ++ suffix := by
  cases failure : state.failure with
  | some reason => exact ⟨[], by simp [step, failure]⟩
  | none => simpa [step, failure] using active_step_preserves_history mode state event

end CWE.CheckUseRuntime
