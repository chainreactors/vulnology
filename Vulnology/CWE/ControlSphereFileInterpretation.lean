import Vulnology.CWE.ControlSphereFileRuntime
import Vulnology.CWE.ControlSphereModel

/-! One admitted observation retains its actual original execution and scope
reference. Diagnostic failure never produces an empty/safe model. Known raw
placement blocking is separate operational evidence, not an error fallback. -/
namespace CWE.ControlSphereFileRuntime

structure Observation where
  captured : Captured
  key : SelectionKey
  raw : RawObservation captured key.boundary
  context : Context
  originalBound : captured.original = some context
  sphereKnown : CheckedInput.lookupUnique Failure.unknownSphere Failure.ambiguousSphere
    key.sphere context.spheres = .ok SphereInterpretation.actorGroup
  member : CheckedInput.lookupUnique Failure.unknownMembership Failure.ambiguousMembership
    (key.boundary,key.sphere,raw.data.actor) context.membership = .ok true
  intended : Bool
  intentKnown : CheckedInput.lookupUnique Failure.unknownIntent Failure.ambiguousIntent
    (IntentKey.mk key.boundary key.sphere raw.data.actor raw.data.resource.path
      raw.data.resource.node.id raw.data.behavior) context.intent = .ok intended

def admit (captured : Captured) (key : SelectionKey) : Inspection Observation := do
  let raw ← rawAt captured key.boundary
  match originalBound : captured.original with
  | none => throw .unknownContext
  | some context =>
      match sphereKnown : CheckedInput.lookupUnique Failure.unknownSphere Failure.ambiguousSphere
          key.sphere context.spheres with
      | .error reason => throw reason
      | .ok (.unsupported tag) => throw (.unsupportedSphere tag)
      | .ok .actorGroup =>
          set (Progress.reference raw.progress InspectionStage.membership)
          match member : CheckedInput.lookupUnique Failure.unknownMembership Failure.ambiguousMembership
              (key.boundary,key.sphere,raw.data.actor) context.membership with
          | .error reason => throw reason
          | .ok false => throw .notSphereMember
          | .ok true =>
              set (Progress.reference raw.progress InspectionStage.intent)
              match intentKnown : CheckedInput.lookupUnique Failure.unknownIntent Failure.ambiguousIntent
                  (IntentKey.mk key.boundary key.sphere raw.data.actor raw.data.resource.path
                    raw.data.resource.node.id raw.data.behavior) context.intent with
              | .error reason => throw reason
              | .ok intended => pure ⟨captured,key,raw,context,originalBound,sphereKnown,member,intended,intentKnown⟩

structure Diagnostic where
  key : SelectionKey
  stage : InspectionStage
  reason : Failure
  deriving DecidableEq
/-- An inspection always returns its whole original capture and immutable
progress, including on metadata failure after committed canonical operations. -/
structure Attempt where
  captured : Captured
  key : SelectionKey
  progress : Progress
  result : Except Failure Observation
  history : List Diagnostic

def inspect (captured : Captured) (key : SelectionKey) (history : List Diagnostic) : Attempt :=
  match (admit captured key).run .input with
  | .ok observation progress => ⟨captured,key,progress,.ok observation,history⟩
  | .error reason progress =>
      ⟨captured,key,progress,.error reason,history ++ [⟨key,progress.stage,reason⟩]⟩

def sameTuple (observation : Observation) (boundary : BoundaryKey) (sphere actor : Nat)
    (resource : Resource) (behavior : Behavior) : Prop :=
  boundary = observation.key.boundary ∧ sphere = observation.key.sphere ∧
  actor = observation.raw.data.actor ∧ resource = observation.raw.data.resource ∧
  behavior = observation.raw.data.behavior

instance instDecidableMatches (observation : Observation) (boundary : BoundaryKey) (sphere actor : Nat)
    (resource : Resource) (behavior : Behavior) :
    Decidable (sameTuple observation boundary sphere actor resource behavior) := by
  unfold sameTuple
  infer_instance

def model (observation : Observation) : ControlSphereExposure BoundaryKey Nat Nat Resource Behavior where
  provided := fun boundary sphere actor resource behavior =>
    sameTuple observation boundary sphere actor resource behavior ∧ observation.raw.data.availability = .available
  intended := fun boundary sphere actor resource behavior =>
    if sameTuple observation boundary sphere actor resource behavior then some observation.intended else none

theorem capture_uses_fixed_canonical_evaluation (request original) :
    (capture request original).request = request ∧ (capture request original).original = original ∧
    (capture request original).result = FileAccessRuntime.evaluate false request := ⟨rfl,rfl,rfl⟩

theorem execute_preserves_whole_original_inputs_result_and_history (request original history) :
    (execute request original history).1.request = request ∧
    (execute request original history).1.original = original ∧
    (execute request original history).1.result = FileAccessRuntime.evaluate false request ∧
    (execute request original history).2 = history ++
      [⟨request.occurrence,FileAccessRuntime.summarize (FileAccessRuntime.evaluate false request)⟩] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem inspection_preserves_captured_request_context_result (captured key history) :
    (inspect captured key history).captured = captured ∧ (inspect captured key history).key = key := by
  unfold inspect
  split <;> exact ⟨rfl,rfl⟩

theorem inspection_error_appends_exact_diagnostic (captured key history reason progress)
    (failed : (admit captured key).run .input = .error reason progress) :
    (inspect captured key history).result = .error reason ∧
    (inspect captured key history).progress = progress ∧
    (inspect captured key history).history = history ++ [⟨key,progress.stage,reason⟩] := by
  simp [inspect,failed]

theorem successful_inspection_retains_original_history (captured key history observation progress)
    (succeeded : (admit captured key).run .input = .ok observation progress) :
    (inspect captured key history).history = history := by simp [inspect,succeeded]

theorem provided_tuple_has_exact_original_boundary_actor_resource_behavior
    {observation boundary sphere actor resource behavior}
    (actual : (model observation).provided boundary sphere actor resource behavior) :
    sameTuple observation boundary sphere actor resource behavior := actual.1

theorem only_actual_available_receipt_provides_a_tuple
    {observation boundary sphere actor resource behavior}
    (actual : (model observation).provided boundary sphere actor resource behavior) :
    observation.raw.data.availability = .available := actual.2

theorem outside_focused_tuple_has_unknown_intent {observation boundary sphere actor resource behavior}
    (outside : ¬ sameTuple observation boundary sphere actor resource behavior) :
    (model observation).intended boundary sphere actor resource behavior = none := by
  simp [model,outside]

theorem confirmed_exposure_uses_original_denied_intent {observation boundary}
    (actual : ExposureOfResourceToWrongSphere (model observation) boundary) :
    observation.intended = false ∧ observation.raw.data.availability = .available := by
  obtain ⟨sphere,actor,resource,behavior,provided,denied⟩ := actual
  have selected := provided.1
  change (if sameTuple observation boundary sphere actor resource behavior then some observation.intended else none) = some false at denied
  rw [if_pos selected] at denied
  exact ⟨Option.some.inj denied,provided.2⟩

theorem known_placement_blocking_excludes_exposure {observation : Observation} {reason}
    (blocked : observation.raw.data.availability = .blocked reason) (boundary) :
    ¬ ExposureOfResourceToWrongSphere (model observation) boundary := by
  apply no_actual_provision_excludes_668
  intro sphere actor resource behavior actual
  have available := actual.2
  rw [blocked] at available
  cases available

theorem approved_original_intent_excludes_exposure {observation : Observation}
    (approved : observation.intended = true) (boundary) :
    ¬ ExposureOfResourceToWrongSphere (model observation) boundary := by
  apply approved_actual_provision_excludes_668
  intro sphere actor resource behavior actual
  simp [model,actual.1,approved]

theorem original_denied_available_observation_is_exposure {observation : Observation}
    (available : observation.raw.data.availability = .available)
    (denied : observation.intended = false) :
    ExposureOfResourceToWrongSphere (model observation) observation.key.boundary := by
  have selected : sameTuple observation observation.key.boundary observation.key.sphere
      observation.raw.data.actor observation.raw.data.resource observation.raw.data.behavior :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  apply actual_unintended_provision_is_668 (sphere := observation.key.sphere)
    (actor := observation.raw.data.actor) (resource := observation.raw.data.resource)
    (behavior := observation.raw.data.behavior)
  · exact ⟨selected,available⟩
  · simp [model,selected,denied]

end CWE.ControlSphereFileRuntime
