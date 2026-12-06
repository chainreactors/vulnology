import Vulnology.CWE.FileInformation
import Vulnology.CWE.FileInformationRuntime

/-! All semantic views bind the exact execution, independent policy and actor.
Placement capability was computed against the actual post-write store. A raw
read/list is separately witnessed; it is not inferred from container permission.
The option projection preserves unknown authorization as none, never false. -/
namespace CWE.FileInformationRuntime

structure Execution where
  scrub : Bool
  request : Request
  policy : Policy
  actor : Nat
  result : Result
  policyBound : request.policy = some policy
  actorBound : request.actor = some actor
  actual : evaluate scrub request = result

def decision [BEq Key] (key : Key) (entries : List (Key × Bool)) : Option Bool :=
  match unique .unknownAuthorization .ambiguousAuthorization key entries with
  | .ok value => some value | .error _ => none
def carries (event : Event) (artifact : Artifact) : Bool :=
  match event with
  | .placed actual _ _ _ | .read _ actual | .listed _ actual => decide (actual = artifact)
  | _ => false
def wasPlaced (trace : List Event) (artifact : Artifact) : Bool :=
  trace.any fun event => match event with
    | .placed actual _ _ _ => decide (actual = artifact) | _ => false
def accessible (execution : Execution) (artifact : Artifact) (actor : Nat) : Bool :=
  actor == execution.actor && execution.result.state.trace.any (fun event => match event with
    | .placed actual _ .available _ => decide (actual = artifact)
    | .read reader actual | .listed reader actual => reader == actor && decide (actual = artifact)
    | _ => false)
def wasRead (trace : List Event) (artifact : Artifact) (actor : Nat) : Bool :=
  trace.any fun event => match event with
    | .read reader actual | .listed reader actual => reader == actor && decide (actual = artifact)
    | _ => false
def isSource (artifact : Artifact) : Bool :=
  match artifact.body with | .source _ => true | _ => false
def wasUnderRoot (trace : List Event) (artifact : Artifact) : Bool :=
  trace.any fun event => match event with
    | .placed actual _ _ under => decide (actual = artifact) && under | _ => false

def contentModel (execution : Execution) : InformationContent Unit Artifact Nat where
  inScope := fun _ => True
  produced := fun _ artifact => execution.result.state.trace.any (fun event => carries event artifact) = true
  contains := fun artifact information => information ∈ artifact.values
  sensitive := fun information => knownSensitive execution.policy information = true
def fileModel (execution : Execution) : FileInformation Unit Artifact Nat Nat where
  content := contentModel execution
  placed := fun _ artifact => wasPlaced execution.result.state.trace artifact = true
  accessible := fun _ artifact actor => accessible execution artifact actor = true
  containerAuthorization := fun actor artifact => decision (actor, artifact.path) execution.policy.containerAuthorization
  informationAuthorization := fun actor information => decision (actor, information) execution.policy.informationAuthorization
  obtained := fun _ artifact actor information =>
    wasRead execution.result.state.trace artifact actor = true ∧ information ∈ artifact.values
def sourceModel (execution : Execution) : SourceInformation Unit Artifact Nat Nat where
  files := fileModel execution
  source := fun artifact => isSource artifact = true
  intendedSourceAccess := fun actor artifact => decision (actor, artifact.path) execution.policy.intendedSourceAccess
  providesSource := fun _ artifact actor => isSource artifact = true ∧ accessible execution artifact actor = true
  includedSource := fun _ artifact =>
    (execution.result.state.trace.contains (.included artifact.path)) = true
def webModel (execution : Execution) : WebRootInformation Unit Artifact Nat Nat where
  files := fileModel execution
  underDocumentRoot := fun _ artifact => wasUnderRoot execution.result.state.trace artifact = true
  insufficientAccessControl := fun _ artifact information =>
    ∃ actor, accessible execution artifact actor = true ∧
      decision (actor, information) execution.policy.informationAuthorization = some false

end CWE.FileInformationRuntime
