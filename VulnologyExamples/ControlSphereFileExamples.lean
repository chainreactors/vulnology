import Vulnology.CWE.ControlSphereFileInterpretation
import VulnologyExamples.FileAccessExamples

/-! Canonical programs, not synthetic access predicates. Reuse the existing
file-access fixture's real Store, routes, policy and request constructor. -/
namespace CWE.ControlSphereFileExamples
open ControlSphereFileRuntime

def boundary (command rawEvent : Nat) : BoundaryKey := ⟨command,rawEvent⟩
def selection (command rawEvent : Nat) (sphere : Nat := 90) : SelectionKey :=
  ⟨boundary command rawEvent,sphere⟩
def intent (command rawEvent : Nat) (path : FileInformationRuntime.Path) (node : Nat)
    (behavior : Behavior) (sphere : Nat := 90) : IntentKey :=
  ⟨boundary command rawEvent,sphere,7,path,node,behavior⟩
def context (keys : List BoundaryKey) (decisions : List (IntentKey × Bool)) : ControlSphereFileRuntime.Context :=
  ⟨[(90,.actorGroup)],keys.map (fun key => ((key,90,7),true)),decisions⟩
def request (commands : List FileInformationRuntime.Command) : FileAccessRuntime.Request :=
  FileAccessExamples.request FileAccessExamples.policy commands

def succeeded (captured : Captured) (key : SelectionKey) : Bool :=
  match (inspect captured key []).result with | .ok _ => true | .error _ => false
/-- Extraction requires an actual successful inspection proof. There is no
default observation, classical choice, or model on an error branch. -/
def admitted (captured : Captured) (key : SelectionKey) (success : succeeded captured key = true) : Observation :=
  match actual : (inspect captured key []).result with
  | .ok observation => observation
  | .error _ => False.elim (by simp [succeeded,actual] at success)
def failureOf (attempt : Attempt) : Option Failure :=
  match attempt.result with | .ok _ => none | .error reason => some reason

def readContext : ControlSphereFileRuntime.Context := context [boundary 0 0,boundary 1 0]
  [(intent 0 0 [10,20] 2 .open,true),(intent 1 0 [10,20] 2 .read,false)]
def readRun : Captured := capture (request [.open [10,20] 1,.read 1]) (some readContext)
def readObservation : Observation := admitted readRun (selection 1 0) (by decide)
def openObservation : Observation := admitted readRun (selection 0 0) (by decide)

theorem actual_public_read_with_original_denial_is_exposure :
    FileInformationRuntime.knownSensitive FileAccessExamples.policy.files 42 = false ∧
    ExposureOfResourceToWrongSphere (model readObservation) (boundary 1 0) := by
  refine ⟨by decide,?_⟩
  exact original_denied_available_observation_is_exposure (by decide) (by decide)

theorem approved_open_still_performs_real_access :
    (model openObservation).provided (boundary 0 0) 90 7 openObservation.raw.data.resource .open ∧
    ¬ ExposureOfResourceToWrongSphere (model openObservation) (boundary 0 0) := by
  constructor
  · exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩
  · exact approved_original_intent_excludes_exposure (by decide) _

theorem an_open_never_substitutes_for_read_behavior :
    (model openObservation).intended (boundary 0 0) 90 7 openObservation.raw.data.resource .read = none ∧
    ¬ (model openObservation).provided (boundary 0 0) 90 7 openObservation.raw.data.resource .read := by
  constructor
  · apply outside_focused_tuple_has_unknown_intent
    decide
  · intro actual
    have same := actual.1.2.2.2.2
    change Behavior.read = Behavior.open at same
    cases same

def wrongObjectContext : ControlSphereFileRuntime.Context := context [boundary 1 0,boundary 3 0]
  [(intent 1 0 [10,20] 2 .read,true),(intent 3 0 [10,21] 3 .read,false)]
def wrongObjectRun : Captured := capture
  (request [.open [10,20] 1,.read 1,.open [10,21] 2,.read 2]) (some wrongObjectContext)
def legitimateRead : Observation := admitted wrongObjectRun (selection 1 0) (by decide)
def wrongRead : Observation := admitted wrongObjectRun (selection 3 0) (by decide)

theorem same_legitimate_actor_can_receive_wrong_object :
    legitimateRead.raw.data.actor = wrongRead.raw.data.actor ∧
    ¬ ExposureOfResourceToWrongSphere (model legitimateRead) (boundary 1 0) ∧
    ExposureOfResourceToWrongSphere (model wrongRead) (boundary 3 0) := by
  exact ⟨rfl,approved_original_intent_excludes_exposure (by decide) _,
    original_denied_available_observation_is_exposure (by decide) (by decide)⟩

def repairedPolicy : FileAccessRuntime.Policy :=
  let capabilities := FileAccessExamples.policy.files.capabilities.map fun entry =>
    if entry.1 == (7,[10,21],FileInformationRuntime.Access.open) then (entry.1,false) else entry
  {FileAccessExamples.policy with files := {FileAccessExamples.policy.files with capabilities := capabilities}}
def repairedRun : Captured := capture
  (FileAccessExamples.request repairedPolicy wrongObjectRun.request.commands) (some wrongObjectContext)
def repairedLegitimateRead : Observation := admitted repairedRun (selection 1 0) (by decide)

theorem repair_preserves_real_authorized_read_and_blocks_only_wrong_object :
    repairedRun.result.outcome = .error (.file .denied) ∧
    FileAccessRuntime.summarize repairedRun.result =
      ⟨.error (.file .denied),[.file .opened,.accessible,.file .read,.accessible,.failed (.file .denied)]⟩ ∧
    (model repairedLegitimateRead).provided (boundary 1 0) 90 7 repairedLegitimateRead.raw.data.resource .read ∧
    ¬ ExposureOfResourceToWrongSphere (model repairedLegitimateRead) (boundary 1 0) ∧
    failureOf (inspect repairedRun (selection 2 0) []) = some (.commandFailed (.file .denied)) ∧
    failureOf (inspect repairedRun (selection 3 0) []) = some (.unreachedCommand (.file .denied)) := by
  refine ⟨by decide,by decide,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,?_,by decide,by decide⟩
  exact approved_original_intent_excludes_exposure (by decide) _

def placementContext : ControlSphereFileRuntime.Context := context [boundary 0 0]
  [(intent 0 0 [10,20] 2 .placementAvailability,false)]
def placementRun : Captured := capture (request [.write [10,20] (.data [43])]) (some placementContext)
def placement : Observation := admitted placementRun (selection 0 0) (by decide)

theorem post_write_availability_is_not_completed_read :
    placement.raw.data.behavior = .placementAvailability ∧
    FileAccessRuntime.summarize placementRun.result =
      ⟨.done,[.file (.placed .available),.accessible]⟩ ∧
    ExposureOfResourceToWrongSphere (model placement) (boundary 0 0) := by
  exact ⟨rfl,by decide,original_denied_available_observation_is_exposure (by decide) (by decide)⟩

def blockedPolicy : FileAccessRuntime.Policy :=
  {FileAccessExamples.policy with files := {FileAccessExamples.policy.files with
    capabilities := [((7,[10,20],.open),false)]}}
def blockedPlacementRun : Captured := capture
  (FileAccessExamples.request blockedPolicy [.write [10,20] (.data [43])]) (some placementContext)
def blockedPlacement : Observation := admitted blockedPlacementRun (selection 0 0) (by decide)

theorem known_blocked_placement_is_a_real_negative_observation :
    blockedPlacementRun.result.outcome = .done ∧
    blockedPlacement.raw.data.availability = .blocked .denied ∧
    ¬ ExposureOfResourceToWrongSphere (model blockedPlacement) (boundary 0 0) := by
  exact ⟨by decide,by decide,known_placement_blocking_excludes_exposure
    (reason := FileInformationRuntime.Failure.denied) (by decide) _⟩

def createContext : ControlSphereFileRuntime.Context := context [boundary 0 0,boundary 0 1]
  [(intent 0 0 [10,22] 5 .placementAvailability,false),
   (intent 0 1 [10] 1 .placementAvailability,true)]
def createRun : Captured := capture (request [.create [10] 22 5 (.data [43])]) (some createContext)
def createdChild : Observation := admitted createRun (selection 0 0) (by decide)
def changedParent : Observation := admitted createRun (selection 0 1) (by decide)

theorem create_has_distinct_exact_child_and_parent_observations :
    createdChild.raw.data.resource.path = [10,22] ∧ changedParent.raw.data.resource.path = [10] ∧
    createdChild.raw.data.resource.version = changedParent.raw.data.resource.version ∧
    createdChild.raw.data.resource.snapshot = changedParent.raw.data.resource.snapshot ∧
    ExposureOfResourceToWrongSphere (model createdChild) (boundary 0 0) ∧
    ¬ ExposureOfResourceToWrongSphere (model changedParent) (boundary 0 1) := by
  exact ⟨rfl,rfl,rfl,rfl,original_denied_available_observation_is_exposure (by decide) (by decide),
    approved_original_intent_excludes_exposure (by decide) _⟩

theorem child_intent_cannot_bind_parent_raw_event :
    failureOf (inspect (capture createRun.request
      (some (context [boundary 0 1] [(intent 0 0 [10,22] 5 .placementAvailability,false)])))
      (selection 0 1) []) = some .unknownIntent := by decide

def overlapContext : ControlSphereFileRuntime.Context :=
  ⟨[(90,.actorGroup),(91,.actorGroup)],
    [((boundary 1 0,90,7),true),((boundary 1 0,91,7),true)],
    [(intent 1 0 [10,20] 2 .read 90,true),(intent 1 0 [10,20] 2 .read 91,false)]⟩
def overlapRun : Captured := capture readRun.request (some overlapContext)
def overlapApproved : Observation := admitted overlapRun (selection 1 0 90) (by decide)
def overlapDenied : Observation := admitted overlapRun (selection 1 0 91) (by decide)

theorem overlapping_original_spheres_have_independent_intent :
    overlapApproved.raw.data.resource = overlapDenied.raw.data.resource ∧
    ¬ ExposureOfResourceToWrongSphere (model overlapApproved) (boundary 1 0) ∧
    ExposureOfResourceToWrongSphere (model overlapDenied) (boundary 1 0) := by
  exact ⟨rfl,approved_original_intent_excludes_exposure (by decide) _,
    original_denied_available_observation_is_exposure (by decide) (by decide)⟩

def failedRun : Captured := capture
  (request [.write [10,20] (.data [43]),.open [10,20] 1,.list 1,.write [10,20] (.data [42])])
  (some (context [boundary 0 0] []))
def oldDiagnostic : Diagnostic := ⟨selection 8 0,.intent,.unknownIntent⟩
def lateMetadataFailure : Attempt := inspect failedRun (selection 0 0) [oldDiagnostic]

theorem metadata_failure_retains_original_first_error_write_prefix_suffix_and_history :
    failureOf lateMetadataFailure = some .unknownIntent ∧
    lateMetadataFailure.captured.result.outcome = .error (.file .notDirectory) ∧
    lateMetadataFailure.captured.result.state.version = 2 ∧
    (FileInformationRuntime.nodeById lateMetadataFailure.captured.result.state.files.store 2).toOption =
      some ⟨2,some 1,20,.data [43]⟩ ∧
    lateMetadataFailure.captured.request.commands.drop 2 = [.list 1,.write [10,20] (.data [42])] ∧
    lateMetadataFailure.history = [oldDiagnostic,⟨selection 0 0,.intent,.unknownIntent⟩] := by decide

theorem failed_original_command_never_becomes_a_successful_frame :
    failureOf (inspect failedRun (selection 2 0) []) = some (.commandFailed (.file .notDirectory)) ∧
    failureOf (inspect failedRun (selection 3 0) []) = some (.unreachedCommand (.file .notDirectory)) := by decide

def earlierContext : ControlSphereFileRuntime.Context := context [boundary 1 0] [(intent 1 0 [10,20] 2 .open,false)]
def earlierRun : Captured := capture failedRun.request (some earlierContext)
def earlierObservation : Observation := admitted earlierRun (selection 1 0) (by decide)
theorem a_later_runtime_failure_does_not_erase_earlier_exposure :
    earlierRun.result.outcome = .error (.file .notDirectory) ∧
    ExposureOfResourceToWrongSphere (model earlierObservation) (boundary 1 0) := by
  exact ⟨by decide,original_denied_available_observation_is_exposure (by decide) (by decide)⟩

theorem initial_unknown_inputs_remain_original_typed_failures :
    failureOf (inspect (capture {readRun.request with store := none} (some readContext)) (selection 0 0) []) =
      some (.runtime (.file .unknownStore)) ∧
    failureOf (inspect (capture {readRun.request with policy := none} (some readContext)) (selection 0 0) []) =
      some (.runtime (.file .unknownPolicy)) ∧
    failureOf (inspect (capture {readRun.request with actor := none} (some readContext)) (selection 0 0) []) =
      some (.runtime (.file .unknownActor)) := by decide

theorem unknown_scope_is_diagnostic_after_real_execution :
    (capture readRun.request none).result.outcome = .done ∧
    failureOf (inspect (capture readRun.request none) (selection 1 0) []) = some .unknownContext ∧
    failureOf (inspect (capture readRun.request (some {readContext with spheres := []})) (selection 1 0) []) =
      some .unknownSphere := by decide

theorem equal_duplicate_or_unsupported_sphere_is_diagnostic :
    failureOf (inspect (capture readRun.request
      (some {readContext with spheres := [(90,.actorGroup),(90,.actorGroup)]})) (selection 1 0) []) =
      some .ambiguousSphere ∧
    failureOf (inspect (capture readRun.request
      (some {readContext with spheres := [(90,.unsupported 17)]})) (selection 1 0) []) =
      some (.unsupportedSphere 17) := by decide

theorem membership_is_explicit_unique_and_required :
    failureOf (inspect (capture readRun.request (some {readContext with membership := []})) (selection 1 0) []) =
      some .unknownMembership ∧
    failureOf (inspect (capture readRun.request
      (some {readContext with membership := [((boundary 1 0,90,7),true),((boundary 1 0,90,7),true)]}))
      (selection 1 0) []) = some .ambiguousMembership ∧
    failureOf (inspect (capture readRun.request
      (some {readContext with membership := [((boundary 1 0,90,7),false)]})) (selection 1 0) []) =
      some .notSphereMember := by decide

theorem intent_is_original_unique_and_behavior_specific :
    failureOf (inspect (capture readRun.request (some {readContext with intent := []})) (selection 1 0) []) =
      some .unknownIntent ∧
    failureOf (inspect (capture readRun.request
      (some {readContext with intent := [(intent 1 0 [10,20] 2 .read,false),(intent 1 0 [10,20] 2 .read,false)]}))
      (selection 1 0) []) = some .ambiguousIntent ∧
    failureOf (inspect (capture readRun.request
      (some {readContext with intent := [(intent 1 0 [10,20] 2 .open,false)]})) (selection 1 0) []) =
      some .unknownIntent := by decide

theorem invalid_indices_do_not_select_another_equal_event :
    failureOf (inspect readRun (selection 5 0) []) = some .unknownCommand ∧
    failureOf (inspect readRun (selection 1 1) []) = some .unknownRawEvent := by decide

def executionPolicy : FileAccessRuntime.Policy :=
  {FileAccessExamples.policy with files := {FileAccessExamples.policy.files with handlers := [([10,21],.protectSource)]}}
def unsupportedRun : Captured := capture
  (FileAccessExamples.request executionPolicy [.open [10,21] 1,.execute 1 1]) (some readContext)
theorem unsupported_behavior_retains_successful_original_execution :
    unsupportedRun.result.outcome = .done ∧
    failureOf (inspect unsupportedRun (selection 1 0) []) = some .unsupportedCommand := by decide

def otherStore : Resource :=
  {readObservation.raw.data.resource with
    snapshot := FileInformationRuntime.replace readObservation.raw.data.resource.snapshot 2 (.data [43])}

theorem full_resource_equality_prevents_store_or_version_borrowing :
    (model readObservation).intended (boundary 1 0) 90 7 otherStore .read = none ∧
    (model readObservation).intended (boundary 1 0) 90 7 openObservation.raw.data.resource .read = none ∧
    (model readObservation).intended (boundary 0 0) 90 7 readObservation.raw.data.resource .read = none := by
  exact ⟨outside_focused_tuple_has_unknown_intent (by decide),
    outside_focused_tuple_has_unknown_intent (by decide),outside_focused_tuple_has_unknown_intent (by decide)⟩

end CWE.ControlSphereFileExamples
