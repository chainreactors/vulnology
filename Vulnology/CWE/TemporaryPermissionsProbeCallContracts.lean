import Vulnology.CWE.TemporaryPermissionsExecutionCore

/-! Original lower-call packets for real retained creation probes.
The intermediate state and complete original return are explicit, including
failures after an actual read/list frame. No evaluator or Action is defined. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- One original lower read, its retained frame, and its actual local observer
return. The caller need not supply a current-store resource or approved intent. -/
def ReadProbeCall (file : Resource) (before : State)
    (returned : Except Failure Unit × State)
    (observation : TemporaryPermissionsRuntime.ReadObservation)
    (operation : Frame) (retained : State) : Prop :=
  ∃ observer,
    CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
    TemporaryPermissionsRuntime.readFile before.environment observer file = .ok observation ∧
    StateT.run (ExceptT.run
      (retainRead (.creationProbe .fileRead) observation)) before =
        (.ok operation.number, retained) ∧
    retained.frames = before.frames ++ [operation] ∧
    StateT.run (ExceptT.run (observeRead operation.number observation)) retained = returned

/-- The analogous original listing packet retains the same actual snapshot
and receipt loop even when a later receipt fails after earlier exposures. -/
def DiscoveryProbeCall (directory : Resource) (before : State)
    (returned : Except Failure Unit × State)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (operation : Frame) (retained : State) : Prop :=
  ∃ observer,
    CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
    TemporaryPermissionsRuntime.listDirectory before.environment observer directory = .ok observation ∧
    StateT.run (ExceptT.run
      (retainListing (.creationProbe .parentDiscovery) observation)) before =
        (.ok operation.number, retained) ∧
    retained.frames = before.frames ++ [operation] ∧
    StateT.run (ExceptT.run (observeDiscovery operation.number observation)) retained = returned

end CWE.TemporaryFileExecution
