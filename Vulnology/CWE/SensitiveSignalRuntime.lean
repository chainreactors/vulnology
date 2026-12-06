import Vulnology.Mod.SensitiveSignalHandler
import Vulnology.Mod.SignalRaceRuntime

/-! The adapter reuses the unchanged signal runtime. Source capabilities below
come from actual feasible body actions, including actions after the first code
position. No dictionary flag, dead suffix or caller-supplied label creates one.
Entry windows use the primitive delivery step, exact stack continuity, unchanged
outer work and no incoming body action. A historical entry alone is not running. -/
namespace CWE.SensitiveSignalRuntime

open SignalRaceRuntime

inductive Location where
  | data (resource : Resource)
  | flag (resource : Resource)
  deriving DecidableEq

def location : Operation → Option Location
  | .beginShared resource | .finishShared resource | .observe resource | .guardedObserve resource
      | .atomic resource | .onceEffect resource => some (.data resource)
  | .setFlag resource => some (.flag resource)
  | _ => none

def HandlerCanExecute (config : Config) (handler : Handler) (operation : Operation) : Prop :=
  ∃ events before event after invocation,
    TransitionSystem.Runs (Step config) (initial config) events before ∧
    Step config before event after ∧
    (execution config).executing before handler invocation ∧ performed config before after handler invocation operation

def HandlerUses (config : Config) (handler : Handler) (resource : Location) : Prop :=
  ∃ operation, HandlerCanExecute config handler operation ∧ location operation = some resource

def IncomingNeedsPrevention (config : Config) (handler : Handler) (resource : Resource) : Prop :=
  HandlerCanExecute config handler (.observe resource) ∨ HandlerCanExecute config handler (.beginShared resource)

def running (state : Machine) (handler : Handler) (invocation : Nat) : Prop :=
  state.frames.any (fun frame => decide (frame.activation = invocation ∧
    (frame.origin = .handler handler .first ∨ frame.origin = .handler handler .second))) = true

instance (state handler invocation) : Decidable (running state handler invocation) := by
  unfold running
  infer_instance

def entryWhileSensitive (config : Config) (before : Machine) (event : Event) (after : Machine)
    (original : Handler) (originalInvocation : Nat) (incoming : Handler) (incomingInvocation : Nat)
    (resource : Location) (scope : Nat) : Prop :=
  match event, resource, after.frames with
  | .deliver _, .data cell, frame :: rest =>
    before.failure = none ∧ after = step config before event ∧ scope = config.scope ∧
    rest = before.frames ∧ frame.activation = incomingInvocation ∧ incomingInvocation = before.nextInvocation ∧
    (frame.origin = .handler incoming .first ∨ frame.origin = .handler incoming .second) ∧
    running before original originalInvocation ∧
    (⟨.frame originalInvocation, cell⟩ : Work) ∈ before.working ∧
    after.working = before.working ∧ after.actions = before.actions
  | _, _, _ => False

instance (config before event after original originalInvocation incoming incomingInvocation resource scope) :
    Decidable (entryWhileSensitive config before event after original originalInvocation incoming incomingInvocation resource scope) := by
  unfold entryWhileSensitive
  split <;> infer_instance

abbrev interpretation (config : Config) : SignalHandlerExclusion (execution config) Location Nat where
  inScope := fun _ scope => scope = config.scope
  running := running
  sharedState := fun original incoming resource scope => scope = config.scope ∧
    HandlerUses config original resource ∧ HandlerUses config incoming resource
  requiresPrevention := fun state _ originalInvocation incoming resource scope =>
    scope = config.scope ∧
    match resource with
    | .data cell => (⟨.frame originalInvocation, cell⟩ : Work) ∈ state.working ∧
        IncomingNeedsPrevention config incoming cell
    | .flag _ => False
  entryWhileSensitive := entryWhileSensitive config

theorem body_capability_from_execution {config handler operation schedule invocation}
    (active : (execution config).executing (execute config schedule (initial config)) handler invocation)
    (actual : performed config (execute config schedule (initial config))
      (step config (execute config schedule (initial config)) (.run invocation)) handler invocation operation) :
    HandlerCanExecute config handler operation :=
  ⟨schedule, _, .run invocation, _, invocation, RaceExecution.execute_runs _ _ _, rfl, active, actual⟩

theorem capability_establishes_resource_use {config handler operation resource}
    (actual : HandlerCanExecute config handler operation) (same : location operation = some resource) :
    HandlerUses config handler resource := ⟨operation, actual, same⟩

end CWE.SensitiveSignalRuntime
