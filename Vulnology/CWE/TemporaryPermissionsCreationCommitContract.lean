import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.CWE.TemporaryPermissionsFrameProperties
import Vulnology.CWE.TemporaryPermissionsCreationPreparation
import Vulnology.CWE.FileStoreCreationProperties

/-! Exact original admitted-creation commit evidence, independent of the
proof that extracts it from a source run. No creation evaluator is defined. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Exact proof evidence of one original admitted-creation commit. Every
equation refers to an existing source call or state; the existential packet,
continuation and commit state introduce no executable preparation or runner. -/
def AdmittedCreationCommit
    (input : Creation) (before after : State) (outcome : Except Failure Unit)
    (frame : Frame) (creator group : Nat) (file directory : Resource) (mode : CreationMode) : Prop :=
  ∃ prepared guardAfter, ∃ continuation : Unit → Action Unit,
    CreationPreparation before input prepared ∧
    (∀ admission : Creation → CreationContext → Action Unit,
      StateT.run (ExceptT.run (createWithAdmission admission input)) before =
        StateT.run (ExceptT.run (admission input prepared >>= continuation)) before) ∧
    StateT.run (ExceptT.run (admitCreation input prepared)) before = (.ok (), guardAfter) ∧
    StateT.run (ExceptT.run (continuation ())) guardAfter = (outcome, after) ∧
    ProspectiveExtension before guardAfter ∧
    ∃ next : FileInformationRuntime.Store,
      FileStoreOperations.createFile before.environment.routes
        [(prepared.directory.path, prepared.parentWrite.granted)] before.files.store
        input.directory input.name input.id (.data input.values) = .ok next ∧
      ∃ extension : FileInformationRuntime.FreshNodeAppend before.files.store next,
        extension.node = ⟨input.id, some prepared.directory.node.id, input.name, .data input.values⟩ ∧
        let control : TemporaryPermissionsRuntime.NodeControl :=
          ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩
        let committed : State := {guardAfter with
          files := {guardAfter.files with store := next}
          environment := {guardAfter.environment with
            controls := guardAfter.environment.controls ++ [(input.id, control)]}
          version := guardAfter.version + 1}
        let emittedAfter : State := {committed with frames := committed.frames ++ [frame]}
        creator = prepared.creator ∧ group = prepared.group ∧ mode = prepared.mode ∧
        file = ⟨before.version + 1, next, prepared.directory.path ++ [input.name], extension.node⟩ ∧
        directory = ⟨before.version + 1, next, prepared.directory.path, prepared.directory.node⟩ ∧
        frame = ⟨committed.frames.length, committed.commandIndex, committed.snapshot,
          .created creator group file directory mode⟩ ∧
        StateT.run (ExceptT.run (atPath (prepared.directory.path ++ [input.name]))) committed =
          (.ok file, committed) ∧
        StateT.run (ExceptT.run (atPath prepared.directory.path)) committed = (.ok directory, committed) ∧
        StateT.run (ExceptT.run (emit (.created creator group file directory mode))) committed =
          (.ok frame.number, emittedAfter) ∧
        FrameExtension NoCreatedFrame emittedAfter after ∧
        ∃ (discoveryOutcome : Except Failure Unit) (discoveryAfter : State),
          StateT.run (ExceptT.run (probeDiscovery directory)) emittedAfter =
            (discoveryOutcome, discoveryAfter) ∧
          (match discoveryOutcome with
           | .error reason => outcome = .error reason ∧ after = discoveryAfter
           | .ok () => StateT.run (ExceptT.run (probeRead file)) discoveryAfter = (outcome, after))

end CWE.TemporaryFileExecution
