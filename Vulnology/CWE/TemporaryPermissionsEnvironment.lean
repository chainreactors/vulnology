import Vulnology.CWE.FileAccessRuntime
import Vulnology.CWE.TemporaryFileExposure
import Vulnology.CWE.TemporaryPermissionsMode

/-! Scoped mode and intent observations over the existing real filesystem.
Only permission metadata lives here; Store, versioned Resource, canonical
resolution and every path walk are reused from the file runtimes. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

structure NodeControl where
  scheme : Option ControlScheme
  mode : Option Mode
  owner : Option Nat
  group : Option Nat
  deriving DecidableEq

structure Environment where
  routes : List (FileInformationRuntime.Path × FileInformationRuntime.Route)
  controls : List (Nat × NodeControl)
  memberships : List ((Nat × Nat) × Bool)
  fileIntent : List ((Nat × Nat × ModeAction) × Bool)
  exposureIntent : List ((Nat × Nat × TemporaryFileExposure ModeAction) × Bool)
  deriving DecidableEq

inductive Failure where
  | file (reason : FileInformationRuntime.Failure)
  | mode (node : Nat) (reason : ModeError)
  | unknownControl (node : Nat) | ambiguousControl (node : Nat)
  | unknownScheme (node : Nat) | unknownMode (node : Nat)
  | unknownOwner (node : Nat) | unknownGroup (node : Nat)
  | unknownMembership (actor group : Nat) | ambiguousMembership (actor group : Nat)
  | unknownFileIntent (actor node : Nat) (action : ModeAction)
  | ambiguousFileIntent (actor node : Nat) (action : ModeAction)
  | unknownExposureIntent (actor node : Nat) (exposure : TemporaryFileExposure ModeAction)
  | ambiguousExposureIntent (actor node : Nat) (exposure : TemporaryFileExposure ModeAction)
  | denied (actor node : Nat) (action : ModeAction)
  | inconsistentResource | unsupportedSourceBody
  deriving DecidableEq

def fromFile (value : Except FileInformationRuntime.Failure Value) : Except Failure Value :=
  value.mapError Failure.file

def fromMode (node : Nat) (value : Except ModeError Value) : Except Failure Value :=
  value.mapError (Failure.mode node)

/-- Reuse the shared unique lookup for arbitrary decidable metadata keys.
Equal duplicate observations are still ambiguous; no alternative is selected. -/
def unique [DecidableEq Key] (missing ambiguous : Failure) (key : Key)
    (entries : List (Key × Value)) : Except Failure Value :=
  @CheckedInput.lookupUnique Failure Key Value
    ⟨fun left right => decide (left = right)⟩ missing ambiguous key entries

abbrev Resource := FileAccessRuntime.Resource

def resolveResource (environment : Environment) (version : Nat)
    (store : FileInformationRuntime.Store) (path : FileInformationRuntime.Path) :
    Except Failure Resource := do
  let resolved ← fromFile (FileInformationRuntime.resolveWithRoutes environment.routes store path)
  pure ⟨version, store, resolved.canonical, resolved.node⟩

def validateResource (environment : Environment) (resource : Resource) :
    Except Failure FileInformationRuntime.Resolved := do
  let actual ← fromFile (FileInformationRuntime.resolveWithRoutes
    environment.routes resource.snapshot resource.path)
  if actual.canonical != resource.path || actual.node != resource.node then
    throw .inconsistentResource
  pure actual

structure PermissionObservation where
  actor : Nat
  node : Nat
  owner : Nat
  principalClass : PrincipalClass
  mode : Mode
  action : ModeAction
  granted : Bool
  deriving DecidableEq

/-- The target node comes from an actual validated resolution/walk. Owner
classification has priority and does not query irrelevant group metadata. -/
def nodePermission (environment : Environment) (actor node : Nat)
    (action : ModeAction) : Except Failure PermissionObservation := do
  let control ← unique (.unknownControl node) (.ambiguousControl node) node environment.controls
  let scheme ← CheckedInput.require (.unknownScheme node) control.scheme
  fromMode node (admitModeBits scheme)
  let mode ← CheckedInput.require (.unknownMode node) control.mode
  let owner ← CheckedInput.require (.unknownOwner node) control.owner
  let principalClass ← if actor = owner then pure PrincipalClass.owner else do
    let group ← CheckedInput.require (.unknownGroup node) control.group
    let membership ← unique (.unknownMembership actor group) (.ambiguousMembership actor group)
      (actor, group) environment.memberships
    fromMode node (classify actor owner (some membership))
  pure ⟨actor, node, owner, principalClass, mode, action,
    (mode.forClass principalClass).permits action⟩

def configuredPermission (environment : Environment) (actor : Nat)
    (resource : Resource) (action : ModeAction) : Except Failure PermissionObservation := do
  let actual ← validateResource environment resource
  nodePermission environment actor actual.node.id action

def requireGrant (observation : PermissionObservation) : Except Failure Unit :=
  if observation.granted then .ok ()
  else .error (.denied observation.actor observation.node observation.action)

structure AncestorObservation where
  resource : Resource
  permission : PermissionObservation
  deriving DecidableEq

/-- Enumerate canonical prefixes, but traverse each with the original walker.
The target itself is excluded: listing a directory does not need its search
bit, while accessing a child includes that directory among the ancestors. -/
def searchAncestors (environment : Environment) (actor : Nat) (target : Resource) :
    Except Failure (List AncestorObservation) := do
  let _ ← validateResource environment target
  let root ← fromFile (FileInformationRuntime.nodeById target.snapshot 0)
  (List.range target.path.length).foldlM (fun observations length => do
    let ancestorPath := target.path.take length
    let node ← fromFile (FileInformationRuntime.walk target.snapshot root ancestorPath)
    if node.body != .directory then throw (.file .notDirectory)
    let permission ← nodePermission environment actor node.id .searchOrExecute
    requireGrant permission
    let resource : Resource := ⟨target.version, target.snapshot, ancestorPath, node⟩
    pure (observations ++ [⟨resource, permission⟩])) []

def intendedFileAction (environment : Environment) (actor : Nat)
    (resource : Resource) (action : ModeAction) : Except Failure Bool := do
  let actual ← validateResource environment resource
  unique (.unknownFileIntent actor actual.node.id action)
    (.ambiguousFileIntent actor actual.node.id action)
    (actor, actual.node.id, action) environment.fileIntent

def intendedExposure (environment : Environment) (actor : Nat)
    (resource : Resource) (exposure : TemporaryFileExposure ModeAction) : Except Failure Bool := do
  let actual ← validateResource environment resource
  unique (.unknownExposureIntent actor actual.node.id exposure)
    (.ambiguousExposureIntent actor actual.node.id exposure)
    (actor, actual.node.id, exposure) environment.exposureIntent

end CWE.TemporaryPermissionsRuntime
