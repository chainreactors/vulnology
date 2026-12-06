import Vulnology.CWE.InitializationProtocol
import Vulnology.CWE.ResourceInitializationModel
import Vulnology.CWE.InitializationUseModel
import Vulnology.CWE.InitializationAttemptModel
import Vulnology.Theories.TraceExtension

/-! All execution evidence comes from canonical Program histories. Immutable
assignment metadata is checked against the actual same-lifetime heap contents.
Unknown knowledge cannot create a positive initialization weakness witness. -/
namespace CWE.InitializationProtocol

open TypedResourceProtocol

structure Snapshot (program : Program) (environment : Environment) where
  trace : List Event
  state : State
  reachable : TransitionSystem.Runs (program.step environment) initial trace state

def Snapshot.after (snapshot : Snapshot program environment) (event : Event) : Snapshot program environment where
  trace := snapshot.trace ++ [event]
  state := (program.dispatch environment snapshot.state event).1
  reachable := snapshot.reachable.snoc rfl

def targetSatisfies (environment : Environment) (state : State) (target : Target)
    (property : Object → Resource → Specification → Prop) : Prop :=
  ∃ object resource settings,
    resolveTarget environment state target = .ok (object, resource, settings) ∧ property object resource settings

theorem targetSatisfies_iff_of_resolved
    {environment state target object resource settings property}
    (resolved : resolveTarget environment state target = .ok (object, resource, settings)) :
    targetSatisfies environment state target property ↔ property object resource settings := by
  constructor
  · rintro ⟨actualObject, actualResource, actualSettings, found, satisfied⟩
    rw [resolved] at found
    rcases Prod.mk.inj (Except.ok.inj found) with ⟨rfl, rest⟩
    rcases Prod.mk.inj rest with ⟨rfl, rfl⟩
    exact satisfied
  · intro satisfied
    exact ⟨object, resource, settings, resolved, satisfied⟩

def knowledge (environment : Environment) (state : State) (target : Target) : Option InitializationState :=
  match initializationState environment state target with
  | .error _ => none
  | .ok status => some status

abbrev releasedAt (state : State) (target : Target) (moment : Nat) : Prop :=
  ∃ audit, audit ∈ state.audit ∧ audit.occurrence = moment ∧
    audit.lifetime = some target.lifetime ∧ audit.outcome = .released

abbrev Snapshot.model (snapshot : Snapshot program environment) : ResourceInitialization Target Nat where
  history := {
    before := Nat.lt
    irreflexive := Nat.lt_irrefl
    transitive := Nat.lt_trans
    inScope := fun target moment => moment = snapshot.state.current ∧
      targetSatisfies environment snapshot.state target (fun _ _ _ => True)
    acquired := fun target moment => ∃ object, object ∈ snapshot.state.objects ∧
      object.pointer.lifetime = target.lifetime ∧ object.occurrence = moment
    lifetimeEnded := releasedAt snapshot.state
    released := releasedAt snapshot.state
    expired := fun _ _ => False
    revoked := fun _ _ => False
    operates := fun target moment => ∃ use, use ∈ snapshot.state.uses ∧
      use.core.resource.lifetime = target.lifetime ∧ target.cell = some use.index ∧ use.occurrence = moment }
  due := fun target moment => targetSatisfies environment snapshot.state target
    (fun _ _ settings => settings.deadline ≤ moment)
  critical := fun target => targetSatisfies environment snapshot.state target
    (fun _ _ settings => settings.critical = true)
  isVariable := fun target => targetSatisfies environment snapshot.state target
    (fun _ _ settings => settings.isVariable = true)
  state := fun target moment => if moment = snapshot.state.current then knowledge environment snapshot.state target else none
  violatesContract := fun target moment => moment = snapshot.state.current ∧
    approved environment snapshot.state target = .ok false

theorem Snapshot.missingResource_of_knownState (snapshot : Snapshot program environment)
    {target object resource settings}
    (resolved : resolveTarget environment snapshot.state target = .ok (object, resource, settings))
    (critical : settings.critical = true) (due : settings.deadline ≤ snapshot.state.current)
    (missing : initializationState environment snapshot.state target = .ok .uninitialized) :
    MissingResourceInitialization snapshot.model target snapshot.state.current := by
  refine ⟨⟨rfl, object, resource, settings, resolved, trivial⟩,
    ⟨object, resource, settings, resolved, critical⟩, ⟨object, resource, settings, resolved, due⟩, ?_⟩
  change (if snapshot.state.current = snapshot.state.current then knowledge environment snapshot.state target else none) = _
  rw [if_pos rfl, knowledge, missing]

theorem Snapshot.improper_of_knownViolation (snapshot : Snapshot program environment)
    {target object resource settings}
    (resolved : resolveTarget environment snapshot.state target = .ok (object, resource, settings))
    (due : settings.deadline ≤ snapshot.state.current)
    (violation : approved environment snapshot.state target = .ok false) :
    ImproperInitialization snapshot.model target snapshot.state.current :=
  ⟨⟨rfl, object, resource, settings, resolved, trivial⟩,
    ⟨object, resource, settings, resolved, due⟩, rfl, violation⟩

theorem Snapshot.before_deadline_excludes_improper (snapshot : Snapshot program environment)
    {target moment object resource settings}
    (resolved : resolveTarget environment snapshot.state target = .ok (object, resource, settings))
    (early : moment < settings.deadline) : ¬ ImproperInitialization snapshot.model target moment :=
  fun bad => Nat.not_le_of_gt early ((targetSatisfies_iff_of_resolved resolved).mp bad.2.1)

structure UseContext (program : Program) (environment : Environment) extends Snapshot program environment where
  request : AccessRequest
  execution : Use
  actual : (readWith program.reading environment state request).2 = .used execution
  sameRequest : execution.request = request
  sameLifetime : execution.core.resource.lifetime = request.pointer.lifetime
  sameIndex : execution.index = commandIndex request.command
  sameOccurrence : execution.occurrence = state.current

abbrev UseContext.target (context : UseContext program environment) : Target :=
  ⟨context.execution.core.resource.lifetime, some context.execution.index⟩

def UseContext.unreliable (context : UseContext program environment) : Prop :=
  match context.execution.outcome with
  | .indeterminate _ | .fault | .undefined => True
  | .value word => targetSatisfies environment context.state context.target (fun _ _ settings =>
    ∃ rule, lookupRule settings.cells context.execution.index = some rule ∧ word ≠ rule.expected)

abbrev UseContext.model (context : UseContext program environment) : InitializationUse Target Nat Use where
  initialization := context.toSnapshot.model
  uses := fun use target moment => use = context.execution ∧ target = context.target ∧ moment = context.execution.occurrence
  unreliable := fun use => use = context.execution ∧ context.unreliable

theorem UseContext.uninitializedResource_of_knownState (context : UseContext program environment)
    {object resource settings}
    (resolved : resolveTarget environment context.state context.target = .ok (object, resource, settings))
    (missing : initializationState environment context.state context.target = .ok .uninitialized) :
    UseOfUninitializedResource context.model context.execution := by
  refine ⟨context.target, context.execution.occurrence,
    ⟨context.sameOccurrence, object, resource, settings, resolved, trivial⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  change (if context.execution.occurrence = context.state.current then knowledge environment context.state context.target else none) = _
  rw [context.sameOccurrence, if_pos rfl, knowledge, missing]

structure AttemptContext (program : Program) (environment : Environment) extends Snapshot program environment where
  request : InitializerRequest
  execution : Attempt
  actual : (initializeWith program.initialization environment state request).2 = .initialized execution
  sameRequest : execution.request = request

abbrev AttemptContext.post (context : AttemptContext program environment) : Snapshot program environment :=
  context.toSnapshot.after (.initializeResource context.request)

abbrev AttemptContext.target (context : AttemptContext program environment) : Target :=
  ⟨context.request.pointer.lifetime, none⟩

abbrev AttemptContext.model (context : AttemptContext program environment) : InitializationAttempt Target Nat Attempt where
  initialization := context.post.model
  attempts := fun attempt target moment => attempt = context.execution ∧ target = context.target ∧ moment = context.post.state.current
  violatesContract := fun attempt => attempt = context.execution ∧
    approved environment context.post.state context.target = .ok false

/-- Missing and inconsistent observations are retained errors. Unknown heap
or initialization metadata is never treated as known uninitialized state. -/
def Snapshot.observeState (snapshot : Snapshot program environment) (target : Target)
    (observed : Option InitializationState) (history : List Failure) :
    Except Failure InitializationState × List Failure :=
  let result := match observed with
    | none => .error .unknownObservation
    | some status => match initializationState environment snapshot.state target with
      | .error reason => .error reason
      | .ok actual => if status = actual then .ok status else .error .inconsistentObservation
  (result, match result with | .ok _ => history | .error reason => history ++ [reason])

theorem checked_read_initialized {environment state request execution}
    (actual : (read environment state request).2 = .used execution) :
    initializationState environment state ⟨request.pointer.lifetime, some (commandIndex request.command)⟩ =
      .ok .initialized := by
  cases memory : state.heap with
  | none => simp [read, readWith, memory, refuse, record] at actual
  | some heap =>
    cases status : initializationState environment state ⟨request.pointer.lifetime, some (commandIndex request.command)⟩ with
    | error reason => simp [read, readWith, memory, status, refuse, record] at actual
    | ok value =>
      cases value with
      | uninitialized => simp [read, readWith, memory, status, refuse, record] at actual
      | initialized => rfl

theorem checked_context_excludes_uninitializedResourceUse
    (context : UseContext program environment) (checked : program.reading = .checked) (use : Use) :
    ¬ UseOfUninitializedResource context.model use := by
  apply initializedActualUses_exclude_useOfUninitializedResource
  rintro target moment ⟨_, rfl, rfl⟩
  have performed : (read environment context.state context.request).2 = .used context.execution := by
    simpa only [checked] using context.actual
  have status := checked_read_initialized performed
  change (if context.execution.occurrence = context.state.current then
    knowledge environment context.state context.target else none) = some .initialized
  rw [context.sameOccurrence, if_pos rfl]
  unfold knowledge UseContext.target
  rw [context.sameLifetime, context.sameIndex, status]

theorem checked_context_excludes_uninitializedVariableUse
    (context : UseContext program environment) (checked : program.reading = .checked) (use : Use) :
    ¬ UseOfUninitializedVariable context.model use := by
  intro actual
  exact checked_context_excludes_uninitializedResourceUse context checked use
    (uninitializedVariableUse_is_same_uninitializedResourceUse actual)

theorem checked_initialize_approved {environment state request execution}
    (actual : (initializeResource environment state request).2 = .initialized execution) :
    approved environment (initializeResource environment state request).1 ⟨request.pointer.lifetime, none⟩ = .ok true := by
  cases resolved : resolvePointer environment state request.pointer with
  | error reason => simp [initializeResource, initializeWith, resolved, refuse, record] at actual
  | ok object =>
    generalize written : stores environment state request.pointer request.assignments = result at actual ⊢
    rcases result with ⟨next, outcome⟩
    cases outcome with
    | some reason => simp [initializeResource, initializeWith, resolved, written] at actual
    | none =>
      cases permitted : approved environment next ⟨request.pointer.lifetime, none⟩ with
      | error reason => simp [initializeResource, initializeWith, resolved, written, permitted, refuse, record] at actual
      | ok correct =>
        cases correct with
        | false => simp [initializeResource, initializeWith, resolved, written, permitted, refuse, record] at actual
        | true =>
          simp only [initializeResource, initializeWith, resolved, written, permitted]
          change approved environment next ⟨request.pointer.lifetime, none⟩ = .ok true
          exact permitted

theorem checked_context_excludes_incorrectInitialization
    (context : AttemptContext program environment) (checked : program.initialization = .checked)
    (attempt : Attempt) : ¬ IncorrectResourceInitialization context.model attempt := by
  apply approvedInitializationAttempts_exclude_incorrectInitialization
  rintro ⟨_, bad⟩
  have actual : (initializeResource environment context.state context.request).2 = .initialized context.execution := by
    simpa only [checked] using context.actual
  have correct := checked_initialize_approved actual
  change approved environment (initializeWith program.initialization environment context.state context.request).1
    ⟨context.request.pointer.lifetime, none⟩ = .ok false at bad
  rw [checked] at bad
  rw [correct] at bad
  cases bad

/-- Every real read returned by the complete repaired caller comes from its
actual checked primitive and an initialized same-lifetime, same-cell pre-state.
Creation/initializer refusals cannot be relabeled as a completed use. -/
theorem checked_run_has_actual_initialized_read {environment state request execution}
    (actual : (run checked environment state request).2 = .used execution) :
    ∃ before pointer,
      (read environment before ⟨pointer, request.command⟩).2 = .used execution ∧
      initializationState environment before ⟨pointer.lifetime, some (commandIndex request.command)⟩ = .ok .initialized := by
  simp only [run, checked] at actual
  split at actual
  · simp_all
  · split at actual
    · simp_all
    · exact ⟨_, _, actual, checked_read_initialized actual⟩
    · simp [refuse, record] at actual
  · simp [refuse, record] at actual

end CWE.InitializationProtocol
