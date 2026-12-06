import Vulnology.CWE.ServedFileModel
import Vulnology.Mod.FileInformationRuntime
import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.ServedFileRuntime

/-! Semantic views retain the actual placement snapshot and command version.
FTP accessibility is assessed using FTP's own service capabilities and raw
transport; it is not Web raw-source accessibility. Only confirmed non-Web
placements have no handler selection; unknown applicable metadata is an error.
The source fragment scopes storage to actual write/create events. -/
namespace CWE.ServedFileRuntime

structure Execution where
  protect : Bool
  request : Request
  policy : Policy
  actor : Nat
  result : Result
  policyBound : request.policy = some policy
  actorBound : request.actor = some actor
  actual : evaluate protect request = result
def isFile (resource : Resource) : Bool :=
  match resource.artifact.body with | .data _ | .source _ => true | .directory => false
def wasStored (execution : Execution) (resource : Resource) : Prop :=
  ∃ placement, .stored placement ∈ execution.result.state.trace ∧ placement.resource = resource
def storageModel (execution : Execution) : RootedFileStorage Unit Resource Host where
  file := fun resource => isFile resource = true
  stored := fun _ resource => wasStored execution resource
  underRoot := fun _ host resource => ∃ placement,
    .stored placement ∈ execution.result.state.trace ∧ placement.resource = resource ∧
      (match host with | .ftp => placement.ftp | .web => placement.web) = true
def contentModel (execution : Execution) : InformationContent Unit Resource Nat where
  inScope := fun _ => True
  produced := fun _ resource => wasStored execution resource
  contains := fun resource information => information ∈ resource.artifact.values
  sensitive := fun information => FileInformationRuntime.knownSensitive execution.policy.files information = true
def ftpAccessible (execution : Execution) (resource : Resource) (actor : Nat) : Prop :=
  actor = execution.actor ∧ ∃ placement,
    .stored placement ∈ execution.result.state.trace ∧ placement.resource = resource ∧
      placement.ftp = true ∧ placement.ftpAccess = some .available
def ftpModel (execution : Execution) : FtpRootInformation Unit Resource Nat Host where
  storage := storageModel execution
  content := contentModel execution
  ftpRoot := .ftp
  insufficientAccessControl := fun _ resource information => ∃ actor,
    ftpAccessible execution resource actor ∧
      FileInformationRuntime.decision (actor,information) execution.policy.files.informationAuthorization = some false
def webModel (execution : Execution) : UnparsedWebStorage Unit Resource Host Extension where
  storage := storageModel execution
  webRoot := .web
  rawOrSupportingCode := fun resource => isFile resource = true
  extension := Resource.extension
  knownUnhandled := fun _ resource extension => ∃ placement selected,
    .stored placement ∈ execution.result.state.trace ∧ placement.resource = resource ∧
      placement.web = true ∧ placement.selection = some selected ∧
      selected.extension = extension ∧ selected.binding = .unhandled
def ftpAccessModel (execution : Execution) : FileAccess Unit Resource Nat where
  fileOrDirectory := fun resource => isFile resource = true
  accessible := fun _ resource actor => ftpAccessible execution resource actor
  authorization := fun actor resource => FileInformationRuntime.decision
    (actor,resource.artifact.path) execution.policy.files.containerAuthorization

end CWE.ServedFileRuntime
