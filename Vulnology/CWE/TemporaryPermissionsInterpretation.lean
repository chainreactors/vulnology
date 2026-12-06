import Vulnology.CWE.TemporaryPermissionsScopedExecution
import Vulnology.Mod.TemporaryPermissionsModel

/-! Positive operation evidence for the integration framework. These predicates
do not label a file temporary or establish an acquisition/creation occurrence;
complete CWE interpretations require that additional actual provenance. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

abbrev ActualConfiguredGrant (environment : Environment) (actor : Nat)
    (resource : Resource) (action : ModeAction) : Prop :=
  ∃ permission, configuredPermission environment actor resource action = .ok permission ∧
    permission.granted = true

abbrev ActualRead (environment : Environment) (actor : Nat) (resource : Resource)
    (observation : ReadObservation) : Prop :=
  readFile environment actor resource = .ok observation ∧ observation.resource = resource

/-- Both complete resource identity and the actual returned name are required.
Membership in a synthetic directory object cannot substitute for the real
lower operation. Parent/version/snapshot remain part of Resource equality. -/
abbrev ActualDiscovery (environment : Environment) (actor : Nat)
    (directory file : Resource) (observation : ListingObservation) : Prop :=
  listDirectory environment actor directory = .ok observation ∧
    observation.directory = directory ∧
    file ∈ FileAccessRuntime.children directory ∧
    file.node.name ∈ observation.artifact.values

end CWE.TemporaryPermissionsRuntime
