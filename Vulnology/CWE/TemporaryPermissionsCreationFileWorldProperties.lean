import Vulnology.CWE.TemporaryPermissionsCreationCommitContract
import Vulnology.CWE.TemporaryPermissionsFileWorldProperties

/-! Bind the real created-frame file world to the final retained result of
the same admitted creation. The original probes may append diagnostics and
fail; neither historical full snapshots nor complete states are equated. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Project a supplied original execution equation into an already established
all-outcome world law. The original operation, result and state are unchanged. -/
private theorem actual_run_retains_original_file_world
    (operation : Action Value) (before after : State) (outcome : Except Failure Value)
    (actual : StateT.run (ExceptT.run operation) before = (outcome, after))
    (preserved : SameFileWorld before
      (StateT.run (ExceptT.run operation) before).2) :
    SameFileWorld before after := by
  simpa only [actual] using preserved

variable {input : Creation} {before after : State} {outcome : Except Failure Unit}
    {frame : Frame} {creator group : Nat} {file directory : Resource} {mode : CreationMode}

/-- The frame remains the exact original commit snapshot. Its Environment,
Store and version also describe the final retained state, for both probe
outcomes. Handles, traces, frame histories and roles are not equated. -/
theorem AdmittedCreationCommit.retains_original_created_file_world
    (commit : AdmittedCreationCommit input before after outcome frame creator group file directory mode) :
    after.fileWorld = frame.snapshot.fileWorld := by
  rcases commit with ⟨prepared, guardAfter, _, _, _, _, _, plans,
    next, _, extension, exactNode, payload⟩
  dsimp only at payload
  rcases payload with ⟨_, _, _, _, _, exactFrame, _, _, _, _,
    discoveryOutcome, discoveryAfter, discoveryRun, remaining⟩
  have discoveryPreserved := actual_run_retains_original_file_world
    (probeDiscovery directory) _ discoveryAfter discoveryOutcome discoveryRun
    (probe_discovery_retains_original_file_world directory _)
  have discoveryWorld : discoveryAfter.fileWorld = frame.snapshot.fileWorld := by
    simpa only [SameFileWorld, exactFrame, State.fileWorld, Snapshot.fileWorld,
      State.snapshot] using discoveryPreserved
  cases discoveryOutcome with
  | error reason =>
      exact (congrArg State.fileWorld remaining.2).trans discoveryWorld
  | ok value =>
      cases value
      have readPreserved := actual_run_retains_original_file_world
        (probeRead file) discoveryAfter after outcome remaining
        (probe_read_retains_original_file_world file discoveryAfter)
      exact Eq.trans readPreserved discoveryWorld

end CWE.TemporaryFileExecution
