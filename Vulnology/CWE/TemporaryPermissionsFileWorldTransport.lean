import Vulnology.CWE.TemporaryPermissionsFileWorld
import Vulnology.CWE.TemporaryPermissionsHistoryStability

/-! Transport original resource evidence across an unchanged file world.
The same resource retains its original snapshot and version. Every query is
the existing query, including all typed failures and false observations.
Handles, trace, frames and principal roles are not equated. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- The supplied resource belongs to this world's original store and version.
This proof relation neither rebuilds a resource nor supplies missing metadata. -/
def ResourceAligned (resource : Resource) (world : FileWorld) : Prop :=
  resource.snapshot = world.2.1 ∧ resource.version = world.2.2

theorem same_file_world_retains_original_resource_alignment
    (before after : State) (same : SameFileWorld before after) (resource : Resource)
    (aligned : ResourceAligned resource before.fileWorld) :
    ResourceAligned resource after.fileWorld := by
  rw [show after.fileWorld = before.fileWorld from same]
  exact aligned

/-- Congruence of the complete original resolver retains every first error
and the entire original successful Resource, including its provenance. -/
theorem same_file_world_retains_complete_resource_resolution
    (before after : State) (same : SameFileWorld before after)
    (path : FileInformationRuntime.Path) :
    TemporaryPermissionsRuntime.resolveResource after.environment after.version after.files.store path =
      TemporaryPermissionsRuntime.resolveResource before.environment before.version before.files.store path := by
  exact congrArg (fun world : FileWorld =>
    TemporaryPermissionsRuntime.resolveResource world.1 world.2.2 world.2.1 path) same

/-- Unfold only the original read-only lookup. This is a result projection,
not equality between the two complete retained execution states. -/
private theorem original_at_path_result (state : State) (path : FileInformationRuntime.Path) :
    (StateT.run (ExceptT.run (atPath path)) state).1 =
      (TemporaryPermissionsRuntime.resolveResource state.environment state.version state.files.store path).mapError
        Failure.scoped := by
  change (StateT.run (ExceptT.run (checkedScope
    (TemporaryPermissionsRuntime.resolveResource state.environment state.version state.files.store path))) state).1 = _
  cases actual : TemporaryPermissionsRuntime.resolveResource
      state.environment state.version state.files.store path with
  | error reason => rfl
  | ok resource => rfl

theorem same_file_world_retains_original_at_path_result
    (before after : State) (same : SameFileWorld before after)
    (path : FileInformationRuntime.Path) :
    (StateT.run (ExceptT.run (atPath path)) after).1 =
      (StateT.run (ExceptT.run (atPath path)) before).1 := by
  rw [original_at_path_result after path, original_at_path_result before path]
  exact congrArg (fun result : Except TemporaryPermissionsRuntime.Failure Resource =>
    result.mapError Failure.scoped)
      (same_file_world_retains_complete_resource_resolution before after same path)

/-- Validation uses the supplied resource's own snapshot. Its complete result
is transported without inventing successful validation of an unknown resource. -/
theorem same_file_world_retains_complete_resource_validation
    (before after : State) (same : SameFileWorld before after) (resource : Resource) :
    TemporaryPermissionsRuntime.validateResource after.environment resource =
      TemporaryPermissionsRuntime.validateResource before.environment resource := by
  have environment : after.environment = before.environment :=
    congrArg (fun world : FileWorld => world.1) same
  exact congrArg (fun environment => TemporaryPermissionsRuntime.validateResource environment resource)
    environment

/-- Reuse the original observation contract. Its fields preserve complete
configured/required permissions, file/exposure intentions and ordered ancestor
content for every explicitly supplied actor. No state actor equality is assumed. -/
theorem same_file_world_retains_complete_resource_observations
    (before after : State) (same : SameFileWorld before after) (resource : Resource)
    (resolved : FileInformationRuntime.Resolved)
    (actual : TemporaryPermissionsRuntime.validateResource before.environment resource = .ok resolved) :
    TemporaryPermissionsRuntime.ResourceObservationStability
      (before.environment, resource) (after.environment, resource) resolved := by
  have environment : after.environment = before.environment :=
    congrArg (fun world : FileWorld => world.1) same
  rw [environment]
  exact TemporaryPermissionsRuntime.ResourceObservationStability.refl _ resolved actual

end CWE.TemporaryFileExecution
