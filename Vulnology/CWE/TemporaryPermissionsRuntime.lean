import Vulnology.CWE.FileAccessRuntime
import Vulnology.CWE.TemporaryFileExposure
import Vulnology.CWE.TemporaryPermissionsMode
import Vulnology.CWE.TemporaryPermissionsEnvironment

/-! Actual scoped reads and directory listings call the original lower file
operations. There is no new filesystem State, Command or run loop here.
Mutation/acquisition integration waits for the single shared store helper. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

/-- This narrowly compiled policy is used only by rawRead/rawList. Unrelated
disclosure tables are unavailable and are never consulted for admitted data
files/directories. No handler or default metadata is fabricated. -/
def operationPolicy (environment : Environment)
    (capabilities : List ((Nat × FileInformationRuntime.Path × FileInformationRuntime.Access) × Bool)) :
    FileInformationRuntime.Policy :=
  { routes := environment.routes
    capabilities
    writable := []
    sensitivity := []
    informationAuthorization := []
    containerAuthorization := []
    intendedSourceAccess := []
    handlers := []
    documentRoot := none }

structure ReadObservation where
  resource : Resource
  ancestors : List AncestorObservation
  permission : PermissionObservation
  artifact : FileInformationRuntime.Artifact
  deriving DecidableEq

def readFile (environment : Environment) (actor : Nat) (resource : Resource) :
    Except Failure ReadObservation := do
  let actual ← validateResource environment resource
  match actual.node.body with
  | .directory => throw (.file .notFile)
  | .source _ => throw .unsupportedSourceBody
  | .data _ => pure ()
  let ancestors ← searchAncestors environment actor resource
  let permission ← configuredPermission environment actor resource .read
  requireGrant permission
  let policy := operationPolicy environment
    [((actor, actual.canonical, .open), permission.granted),
     ((actor, actual.canonical, .read), permission.granted)]
  let obtained ← fromFile (FileInformationRuntime.rawRead policy actor resource.snapshot actual)
  pure ⟨resource, ancestors, permission, obtained⟩

structure ListingObservation where
  directory : Resource
  ancestors : List AncestorObservation
  permission : PermissionObservation
  artifact : FileInformationRuntime.Artifact
  deriving DecidableEq

def listDirectory (environment : Environment) (actor : Nat) (directory : Resource) :
    Except Failure ListingObservation := do
  let actual ← validateResource environment directory
  if actual.node.body != .directory then throw (.file .notDirectory)
  let ancestors ← searchAncestors environment actor directory
  let permission ← configuredPermission environment actor directory .read
  requireGrant permission
  let policy := operationPolicy environment
    [((actor, actual.canonical, .open), permission.granted),
     ((actor, actual.canonical, .list), permission.granted)]
  let obtained ← fromFile (FileInformationRuntime.rawList policy actor directory.snapshot actual)
  pure ⟨directory, ancestors, permission, obtained⟩

end CWE.TemporaryPermissionsRuntime
