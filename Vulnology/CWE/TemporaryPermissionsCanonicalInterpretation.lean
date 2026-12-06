import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.Mod.TemporaryPermissionsModel

/-! One interpretation of actual temporary-permission evidence for the two
closed canonical modes. Historical resources, frames and lower operations are
shared; neither mode admits an arbitrary evaluator or synthesized effect. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Both concrete resources belong to this historical frame, including its
original store version. Later metadata cannot reinterpret that frame. -/
structure AtSnapshot (snapshot : Snapshot) (resource : Resource) : Prop where
  version : resource.version = snapshot.version
  store : resource.snapshot = snapshot.files.store

namespace CanonicalEvidence

/-- Reindex only the event domain; the supplied model remains the semantic owner. -/
def reindexAssignment {SourceEvent : Type u} {TargetEvent : Type v}
    {ActorType : Type w} {ResourceType : Type x} {ActionType : Type y}
    (model : PermissionAssignment TargetEvent ActorType ResourceType ActionType)
    (view : SourceEvent → TargetEvent) :
    PermissionAssignment SourceEvent ActorType ResourceType ActionType where
  inScope := fun event => model.inScope (view event)
  occurred := fun event => model.occurred (view event)
  target := fun event => model.target (view event)
  phase := fun event => model.phase (view event)
  intended := fun event => model.intended (view event)
  actual := fun event => model.actual (view event)

def reindexExposureModel {SourceEvent : Type u} {TargetEvent : Type v}
    {ActorType : Type w} {ResourceType : Type x}
    {DirectoryAction : Type y} {AccessAction : Type z}
    (model : TemporaryDirectoryPermissions TargetEvent ActorType ResourceType DirectoryAction AccessAction)
    (view : SourceEvent → TargetEvent) :
    TemporaryDirectoryPermissions SourceEvent ActorType ResourceType DirectoryAction AccessAction where
  control := reindexAssignment model.control view
  file := fun event => model.file (view event)
  temporaryFile := fun event => model.temporaryFile (view event)
  createdIn := fun event => model.createdIn (view event)
  directoryEnables := fun event => model.directoryEnables (view event)
  exposureIntent := fun event => model.exposureIntent (view event)

variable {mode : EvaluationMode} {run : CanonicalActualRun mode}

structure ActualFrame (run : CanonicalActualRun mode) where
  frame : Frame
  actual : frame ∈ run.result.frames

/-- Indexing requires a proved bound; there is no default frame or resource. -/
def frameAt (run : CanonicalActualRun mode) (index : Fin run.result.frames.length) : ActualFrame run :=
  ⟨run.result.frames[index.val], List.getElem_mem index.isLt⟩

structure CreationEvidence (run : CanonicalActualRun mode) where
  located : ActualFrame run
  creator : Nat
  group : Nat
  file : Resource
  directory : Resource
  mode : CreationMode
  created : located.frame.effect = .created creator group file directory mode
  fileSnapshot : AtSnapshot located.frame.snapshot file
  directorySnapshot : AtSnapshot located.frame.snapshot directory
  parent : FileAccessRuntime.directlyInside directory file

structure ReadEvidence (run : CanonicalActualRun mode) where
  located : ActualFrame run
  origin : OperationOrigin
  observation : TemporaryPermissionsRuntime.ReadObservation
  read : located.frame.effect = .read origin observation
  snapshot : AtSnapshot located.frame.snapshot observation.resource
  lower : TemporaryPermissionsRuntime.readFile located.frame.snapshot.environment
    observation.permission.actor observation.resource = .ok observation
  original : .read observation.permission.actor observation.artifact ∈
    located.frame.snapshot.files.trace

structure ListingEvidence (run : CanonicalActualRun mode) where
  located : ActualFrame run
  origin : OperationOrigin
  observation : TemporaryPermissionsRuntime.ListingObservation
  listed : located.frame.effect = .listed origin observation
  snapshot : AtSnapshot located.frame.snapshot observation.directory
  lower : TemporaryPermissionsRuntime.listDirectory located.frame.snapshot.environment
    observation.permission.actor observation.directory = .ok observation
  original : .listed observation.permission.actor observation.artifact ∈
    located.frame.snapshot.files.trace

/-- The actual source opener may be the product owner. The independent observer
is the subject of the configured grant; no hostile open/read is a CWE-378 premise. -/
structure AcquisitionEvent (run : CanonicalActualRun mode) where
  located : ActualFrame run
  decision : AcquisitionDecision
  configured : located.frame.effect = .configured decision
  creation : CreationEvidence run
  acquisition : ActualFrame run
  handle : FileInformationRuntime.Handle
  intent : OpenIntent
  opened : acquisition.frame.effect = .opened decision.resource handle intent
    (some creation.located.frame.number)
  fileIntent : intent ≠ .directoryList
  creationReference : decision.creationFrame = creation.located.frame.number
  acquisitionReference : decision.acquisitionFrame = acquisition.frame.number
  creationBefore : creation.located.frame.number < acquisition.frame.number
  acquisitionBefore : acquisition.frame.number < located.frame.number
  sameTemporaryNode : decision.resource.node = creation.file.node
  resourceSnapshot : AtSnapshot located.frame.snapshot decision.resource
  acquiredSnapshot : AtSnapshot acquisition.frame.snapshot decision.resource
  originalHandle : handle ∈ acquisition.frame.snapshot.files.handles
  originalOpen : .opened handle ∈ acquisition.frame.snapshot.files.trace
  sameEnvironment : acquisition.frame.snapshot.environment = located.frame.snapshot.environment
  observer : located.frame.snapshot.observer = some decision.permission.actor
  permission : TemporaryPermissionsRuntime.configuredPermission located.frame.snapshot.environment
    decision.permission.actor decision.resource decision.permission.action = .ok decision.permission
  knownIntent : TemporaryPermissionsRuntime.intendedFileAction located.frame.snapshot.environment
    decision.permission.actor decision.resource decision.permission.action = .ok decision.intended
  relevant : decision.permission.action = .read ∨ decision.permission.action = .write
  granted : decision.permission.granted = true

/-- Expand the one configured-grant semantic body in the caller's actual
evidence schema. No runtime evidence conversion enters model reduction. -/
macro "temporaryAcquisitionModel% " frames:term : term =>
  `({
      assignment :=
        { inScope := fun event => event.located.frame ∈ $frames
          occurred := fun event => event.acquisition.frame ∈ $frames
          target := fun event => event.decision.resource
          phase := fun _ => .runtime
          actual := fun event actor resource action =>
            actor = event.decision.permission.actor ∧ resource = event.decision.resource ∧
              action = event.decision.permission.action ∧ event.decision.permission.granted = true
          intended := fun event actor resource action =>
            actor = event.decision.permission.actor ∧ resource = event.decision.resource ∧
              action = event.decision.permission.action ∧ event.decision.intended = true }
      temporaryFile := fun event resource => resource.node = event.creation.file.node
      acquired := fun event resource => resource = event.decision.resource ∧
        event.acquisition.frame.effect = .opened resource event.handle event.intent
          (some event.creation.located.frame.number)
      fileRelevantAction := fun action => action = .read ∨ action = .write
    })

def acquisitionModel (run : CanonicalActualRun mode) :
    TemporaryFilePermissions (AcquisitionEvent run) Nat Resource ModeAction :=
  temporaryAcquisitionModel% (run.result.frames)

theorem acquisition_weakness_exactly_matches_known_unintended_grant
    (event : AcquisitionEvent run) :
    InsecureTemporaryFilePermissions (acquisitionModel run) event ↔
      event.decision.intended = false := by
  constructor
  · rintro ⟨actor, action, _, _, _, _, _, actual, unintended⟩
    rcases actual with ⟨rfl, _, rfl, _⟩
    cases known : event.decision.intended with
    | false => rfl
    | true => exact False.elim (unintended ⟨rfl, rfl, rfl, known⟩)
  · intro unintended
    refine ⟨event.decision.permission.actor, event.decision.permission.action,
      event.located.actual, event.acquisition.actual, event.sameTemporaryNode,
      ⟨rfl, event.opened⟩, event.relevant, ⟨rfl, rfl, rfl, event.granted⟩, ?_⟩
    rintro ⟨_, _, _, intended⟩
    rw [unintended] at intended
    contradiction

/-- Refinement requires a real lower read by the same observer on the same
resource and original environment. This fragment has no completed-write claim. -/
def effectiveAccess (run : CanonicalActualRun mode) (event : AcquisitionEvent run)
    (actor : Nat) (resource : Resource) (action : ModeAction) : Prop :=
  action = .read ∧ ∃ read : ReadEvidence run,
    read.observation.permission.actor = actor ∧ read.observation.resource = resource ∧
    read.located.frame.snapshot.environment = event.located.frame.snapshot.environment

theorem effective_refinement_requires_the_same_actual_lower_read
    (event : AcquisitionEvent run)
    (weakness : EffectivelyAccessibleTemporaryFilePermissions
      (acquisitionModel run) (effectiveAccess run) event) :
    ∃ read : ReadEvidence run,
      read.observation.permission.actor = event.decision.permission.actor ∧
      read.observation.resource = event.decision.resource ∧
      event.decision.permission.action = .read ∧
      read.located.frame.snapshot.environment = event.located.frame.snapshot.environment := by
  rcases weakness with ⟨actor, action, grant, access⟩
  rcases grant with ⟨_, _, _, _, _, ⟨rfl, _, rfl, _⟩, _⟩
  rcases access with ⟨readAction, read, sameActor, sameFile, sameEnvironment⟩
  exact ⟨read, sameActor, sameFile, readAction, sameEnvironment⟩

/-- Each constructor retains an actual new lower effect and exact source frame.
Discovery is a real matching name; read access retains actual parent search. -/
inductive Enablement (run : CanonicalActualRun mode) (decision : ExposureDecision)
    (snapshot : Snapshot) : Type where
  | discovery (listing : ListingEvidence run)
      (reference : decision.operationFrame = listing.located.frame.number)
      (environment : listing.located.frame.snapshot.environment = snapshot.environment)
      (directory : listing.observation.directory = decision.directory)
      (actor : listing.observation.permission.actor = decision.actor)
      (permission : listing.observation.permission = decision.directoryPermission)
      (exposure : decision.exposure = .existence)
      (child : decision.file ∈ FileAccessRuntime.children decision.directory)
      (name : decision.file.node.name ∈ listing.observation.artifact.values)
  | read (read : ReadEvidence run)
      (reference : decision.operationFrame = read.located.frame.number)
      (environment : read.located.frame.snapshot.environment = snapshot.environment)
      (file : read.observation.resource = decision.file)
      (actor : read.observation.permission.actor = decision.actor)
      (exposure : decision.exposure = .access .read)
      (parentSearch : ∃ ancestor ∈ read.observation.ancestors,
        ancestor.resource = decision.directory ∧ ancestor.permission = decision.directoryPermission)

structure ExposureEvent (run : CanonicalActualRun mode) where
  located : ActualFrame run
  decision : ExposureDecision
  exposed : located.frame.effect = .exposed decision
  creation : CreationEvidence run
  creationReference : decision.creationFrame = creation.located.frame.number
  creationBefore : creation.located.frame.number < located.frame.number
  operationBefore : decision.operationFrame < located.frame.number
  sameTemporaryNode : decision.file.node = creation.file.node
  sameParent : decision.directory.node = creation.directory.node
  fileSnapshot : AtSnapshot located.frame.snapshot decision.file
  directorySnapshot : AtSnapshot located.frame.snapshot decision.directory
  parent : FileAccessRuntime.directlyInside decision.directory decision.file
  permissionActor : decision.directoryPermission.actor = decision.actor
  permissionNode : decision.directoryPermission.node = decision.directory.node.id
  granted : decision.directoryPermission.granted = true
  permission : TemporaryPermissionsRuntime.configuredPermission located.frame.snapshot.environment
    decision.actor decision.directory decision.directoryPermission.action = .ok decision.directoryPermission
  knownIntent : TemporaryPermissionsRuntime.intendedExposure located.frame.snapshot.environment
    decision.actor decision.file decision.exposure = .ok decision.intended
  enabled : Enablement run decision located.frame.snapshot

/-- Directory approval is independent and intentionally supplied as an arbitrary
Prop relation. CWE-379 never examines it and certifies no unrelated CWE-732 intent. -/
def exposureModel (run : CanonicalActualRun mode)
    (directoryIntent : ExposureEvent run → Nat → Resource → ModeAction → Prop) :
    TemporaryDirectoryPermissions (ExposureEvent run) Nat Resource ModeAction ModeAction where
  control :=
    { inScope := fun event => event.located.frame ∈ run.result.frames
      occurred := fun event => event.creation.located.frame ∈ run.result.frames
      target := fun event => event.decision.directory
      phase := fun _ => .runtime
      actual := fun event actor resource action =>
        actor = event.decision.actor ∧ resource = event.decision.directory ∧
          action = event.decision.directoryPermission.action ∧ event.decision.directoryPermission.granted = true
      intended := directoryIntent }
  file := fun event => event.decision.file
  temporaryFile := fun event resource => resource.node = event.creation.file.node
  createdIn := fun event file directory => file = event.decision.file ∧
    directory = event.decision.directory ∧ FileAccessRuntime.directlyInside directory file
  directoryEnables := fun event actor directory file action exposure =>
    actor = event.decision.actor ∧ directory = event.decision.directory ∧
      file = event.decision.file ∧ action = event.decision.directoryPermission.action ∧
      exposure = event.decision.exposure ∧ Nonempty (Enablement run event.decision event.located.frame.snapshot)
  exposureIntent := fun event actor file exposure =>
    if actor = event.decision.actor ∧ file = event.decision.file ∧ exposure = event.decision.exposure then
      some event.decision.intended else none

theorem directory_weakness_is_independent_of_directory_approval
    (first second : ExposureEvent run → Nat → Resource → ModeAction → Prop)
    (event : ExposureEvent run) :
    InsecureTemporaryDirectoryPermissions (exposureModel run first) event ↔
      InsecureTemporaryDirectoryPermissions (exposureModel run second) event := by
  rfl

theorem exposure_weakness_exactly_matches_known_unintended_exposure
    (directoryIntent : ExposureEvent run → Nat → Resource → ModeAction → Prop)
    (event : ExposureEvent run) :
    InsecureTemporaryDirectoryPermissions (exposureModel run directoryIntent) event ↔
      event.decision.intended = false := by
  constructor
  · rintro ⟨actor, action, exposure, _, _, _, _, actual, enabled, unintended⟩
    rcases actual with ⟨rfl, _, rfl, _⟩
    rcases enabled with ⟨_, _, _, _, rfl, _⟩
    simpa [exposureModel] using unintended
  · intro unintended
    refine ⟨event.decision.actor, event.decision.directoryPermission.action, event.decision.exposure,
      event.located.actual, event.creation.located.actual, event.sameTemporaryNode,
      ⟨rfl, rfl, event.parent⟩, ⟨rfl, rfl, rfl, event.granted⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, ⟨event.enabled⟩⟩, ?_⟩
    simp [exposureModel, unintended]

theorem acquisition_evidence_retains_real_creation_open_and_known_intent
    (event : AcquisitionEvent run) :
    event.creation.located.frame ∈ run.result.frames ∧
      event.acquisition.frame ∈ run.result.frames ∧
      event.located.frame ∈ run.result.frames ∧
      TemporaryPermissionsRuntime.intendedFileAction event.located.frame.snapshot.environment
        event.decision.permission.actor event.decision.resource event.decision.permission.action =
          .ok event.decision.intended := by
  exact ⟨event.creation.located.actual, event.acquisition.actual, event.located.actual, event.knownIntent⟩

theorem exposure_evidence_retains_real_creation_parent_and_known_intent
    (event : ExposureEvent run) :
    event.creation.located.frame ∈ run.result.frames ∧
      event.located.frame ∈ run.result.frames ∧
      FileAccessRuntime.directlyInside event.decision.directory event.decision.file ∧
      TemporaryPermissionsRuntime.intendedExposure event.located.frame.snapshot.environment
        event.decision.actor event.decision.file event.decision.exposure = .ok event.decision.intended := by
  exact ⟨event.creation.located.actual, event.located.actual, event.parent, event.knownIntent⟩

theorem rejected_input_cannot_supply_an_actual_frame
    (run : CanonicalActualRun mode) (input : Request) (reason : Failure)
    (rejected : run.result = .rejected input reason) : ¬ Nonempty (ActualFrame run) := by
  rintro ⟨frame⟩
  have actual := frame.actual
  rw [rejected] at actual
  exact List.not_mem_nil actual

end CanonicalEvidence

end CWE.TemporaryFileExecution
