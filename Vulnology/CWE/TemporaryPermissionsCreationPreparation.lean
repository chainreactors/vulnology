import Vulnology.CWE.TemporaryPermissionsExecutionCore

/-! Original checked preparation evidence for temporary-file creation.
This contract contains no preparation evaluator or proof of reachability. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Only original checked outcomes are recorded. This is a proposition about
the supplied original state/input/context, not a preparation evaluator. -/
structure CreationPreparation (before : State) (input : Creation) (prepared : CreationContext) : Prop where
  creator : CheckedInput.require Failure.unknownCreator before.creator = .ok prepared.creator
  parent : TemporaryPermissionsRuntime.resolveResource before.environment before.version
    before.files.store input.directory = .ok prepared.directory
  directory : (prepared.directory.node.body != .directory) = false
  scheme : CheckedInput.require (Failure.unknownCreationScheme input.id) input.scheme = .ok prepared.scheme
  mode : (creationMode prepared.scheme input.requested input.apiDefault input.umask).mapError
    (Failure.creationMode input.id) = .ok prepared.mode
  group : CheckedInput.require (Failure.unknownCreationGroup input.id) input.group = .ok prepared.group
  ancestors : ∃ observations, TemporaryPermissionsRuntime.searchAncestors
    before.environment prepared.creator prepared.directory = .ok observations
  search : ∃ permission, TemporaryPermissionsRuntime.configuredPermission before.environment
    prepared.creator prepared.directory .searchOrExecute = .ok permission ∧
      TemporaryPermissionsRuntime.requireGrant permission = .ok ()
  write : TemporaryPermissionsRuntime.configuredPermission before.environment
    prepared.creator prepared.directory .write = .ok prepared.parentWrite
  writeGranted : TemporaryPermissionsRuntime.requireGrant prepared.parentWrite = .ok ()
  freshControl : (before.environment.controls.any fun entry => entry.1 == input.id) = false

end CWE.TemporaryFileExecution
