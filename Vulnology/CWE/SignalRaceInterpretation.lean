import Vulnology.CWE.SignalRaceCWE364
import Vulnology.CWE.RaceExecution
import Vulnology.CWE.SignalRaceRuntime

namespace CWE.SignalRaceRuntime

def executing (state : Machine) (handler : Handler) (invocation : Nat) : Prop :=
  match state.frames with
  | frame :: _ => frame.activation = invocation ∧
      (frame.origin = .handler handler .first ∨ frame.origin = .handler handler .second)
  | [] => False

instance (state handler invocation) : Decidable (executing state handler invocation) := by
  unfold executing
  split <;> infer_instance

def suspended (state : Machine) (invocation : Nat) (interrupted : Context) : Prop :=
  match state.frames with
  | [] => False
  | frame :: rest => frame.activation = invocation ∧ frame.returnTo = some interrupted ∧
      rest.head?.map (fun parent => Context.frame parent.activation) = some interrupted

instance (state invocation interrupted) : Decidable (suspended state invocation interrupted) := by
  unfold suspended
  split <;> infer_instance

abbrev execution (config : Config) : SignalExecution Machine Event Handler Signal Nat Context where
  step := Step config
  inScope := fun _ => True
  defined := fun _ => True
  delivers := fun before event after handler signal invocation interrupted =>
    event = .deliver (signalId signal) ∧ config.association signal = some handler ∧
    invocation = before.nextInvocation ∧
    before.frames.head?.map (fun frame => Context.frame frame.activation) = some interrupted ∧
    after.entries = before.entries ++ [⟨invocation, handler, signal, interrupted, config.scope⟩]
  executing := executing
  suspended := suspended

def actionResource : Operation → Option Resource
  | .beginShared resource | .observe resource | .guardedObserve resource | .atomic resource => some resource
  | _ => none

def requiresStable : Operation → Bool
  | .beginShared _ | .observe _ | .guardedObserve _ => true
  | _ => false

/-- Exact action extension excludes a blocked guard, refused operation,
wrong activation, halted suffix and unexecuted code. -/
def performed (config : Config) (before after : Machine) (handler : Handler) (invocation : Nat)
    (operation : Operation) : Prop :=
  match before.frames with
  | frame :: _ =>
    frame.activation = invocation ∧
    (frame.origin = .handler handler .first ∨ frame.origin = .handler handler .second) ∧
    frame.code.head? = some operation ∧
    after.actions = before.actions ++ [⟨invocation, frame.origin, operation, config.scope⟩]
  | [] => False

instance (config before after handler invocation operation) :
    Decidable (performed config before after handler invocation operation) := by
  unfold performed
  split <;> infer_instance

def access (config : Config) (before after : Machine) (handler : Handler) (invocation : Nat)
    (resource : Resource) : Prop :=
  match before.frames.head?.bind (fun frame => frame.code.head?) with
  | none => False
  | some operation => actionResource operation = some resource ∧ performed config before after handler invocation operation

instance (config before after handler invocation resource) :
    Decidable (access config before after handler invocation resource) := by
  unfold access
  split <;> infer_instance

def permitted (state : Machine) (resource : Resource) : Prop :=
  match state.frames.head?.bind (fun frame => frame.code.head?) with
  | none => True
  | some operation => requiresStable operation = false ∨ busy state resource = false

instance (state resource) : Decidable (permitted state resource) := by
  unfold permitted
  split <;> infer_instance

abbrev timing (config : Config) : SignalTimingContract (execution config) Resource Assumption where
  sensitiveWork := fun state interrupted resource _ => (⟨interrupted, resource⟩ : Work) ∈ state.working
  access := fun before _ after handler invocation resource => access config before after handler invocation resource
  permitted := fun state _ _ resource _ => permitted state resource

abbrev control (config : Config) : SignalReturnContract (execution config) where
  required := fun _ => config.returnPolicy = .mustResume
  allowed := fun interrupted destination => interrupted = destination ∨ config.returnPolicy = .mayEscape
  transfers := fun before _ after handler invocation destination =>
    performed config before after handler invocation (.jump destination) ∧
    after.transfers = before.transfers ++ [⟨invocation, destination⟩]

def invocationScope (config : Config) (before after : Machine) (handler : Handler)
    (invocation scope : Nat) : Prop :=
  scope = config.scope ∧
    match after.entries.getLast?, before.frames.head? with
    | some entry, some frame => entry.invocation = invocation ∧ entry.handler = handler ∧
        entry.scope = scope ∧ entry.interrupted = .frame frame.activation ∧
        after.entries = before.entries ++ [entry]
    | _, _ => False

instance (config before after handler invocation scope) :
    Decidable (invocationScope config before after handler invocation scope) := by
  unfold invocationScope
  split <;> infer_instance

abbrev cardinality (config : Config) : SignalCardinalityContract (execution config) Nat Resource where
  requiresAtMostOnce := fun handler scope subject => scope = config.scope ∧
    match subject with
    | .handlerEntry => config.entryPolicy handler ≠ .unrestricted
    | .effect resource => config.onceEffect handler = some resource
  invocationScope := fun before _ after handler invocation scope => invocationScope config before after handler invocation scope
  performs := fun before _ after handler invocation scope resource =>
    scope = config.scope ∧ performed config before after handler invocation (.onceEffect resource)

end CWE.SignalRaceRuntime
