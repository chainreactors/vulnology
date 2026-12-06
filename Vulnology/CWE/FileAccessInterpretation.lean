import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.FileAccessRuntime

/-! Each semantic resource retains the exact command version and actual store.
The actor and independently approved policy are bound to the real evaluation.
Unknown/ambiguous authorization projects to none, never unauthorized. -/
namespace CWE.FileAccessRuntime

structure Execution where
  protect : Bool
  request : Request
  policy : Policy
  actor : Nat
  result : Result
  policyBound : request.policy = some policy
  actorBound : request.actor = some actor
  actual : evaluate protect request = result

def fileModel (execution : Execution) : FileAccess Unit Resource Nat where
  fileOrDirectory := fun resource => resource.node ∈ resource.snapshot
  accessible := fun _ resource actor => actor = execution.actor ∧
    Event.accessible resource actor ∈ execution.result.state.trace
  authorization := fun actor resource =>
    (approval execution.policy (.accessible resource actor)).toOption

def listingModel (execution : Execution) : DirectoryListing Unit Resource Nat where
  files := fileModel execution
  directory := fun resource => resource.node.body = .directory
  directlyInside := directlyInside
  providedIndex := fun _ directory actor resources => actor = execution.actor ∧
    Event.indexed directory actor resources ∈ execution.result.state.trace ∧
    resources = children directory
  listingIntent := fun actor directory =>
    (approval execution.policy (.indexed directory actor [])).toOption

end CWE.FileAccessRuntime
