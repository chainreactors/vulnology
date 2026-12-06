import Vulnology.CWE.DescriptorStages
import Vulnology.CWE.DescriptorProperties

/-! Closed canonical program evidence. Every complete command result and the
whole evaluate equation comes from ordinary-kernel-checked descriptor stages.
The runtime is the symbolic original process/file composition, not a host OS
frontend. No source mapping or coverage registration is implied. -/
namespace CWE.DescriptorExamples
open DescriptorRuntime DescriptorReplayEvidence

def leak : AdmittedRun := ((certifiedRun leakRequest DescriptorStages.leak_value
  DescriptorStages.leak_evaluate).admit.toOption).get (by decide +kernel)
def repaired : AdmittedRun := ((certifiedRun repairedRequest DescriptorStages.repaired_value
  DescriptorStages.repaired_evaluate).admit.toOption).get (by decide +kernel)
def readRun : AdmittedRun := ((certifiedRun readRequest DescriptorStages.readRun_value
  DescriptorStages.readRun_evaluate).admit.toOption).get (by decide +kernel)
def writeRun : AdmittedRun := ((certifiedRun writeRequest DescriptorStages.writeRun_value
  DescriptorStages.writeRun_evaluate).admit.toOption).get (by decide +kernel)
def forkClosed : AdmittedRun := ((certifiedRun forkClosedRequest DescriptorStages.forkClosed_value
  DescriptorStages.forkClosed_evaluate).admit.toOption).get (by decide +kernel)
def leakedExposure : Exposure := (leak.machine.exposures[1]?).get (by decide +kernel)
def repairedExposure : Exposure := (repaired.machine.exposures[0]?).get (by decide +kernel)
def writeExposure : Exposure := (writeRun.machine.exposures[1]?).get (by decide +kernel)

theorem two_actual_invocations_preserve_child_PID :
    (leak.machine.invocations.map fun invocation =>
      (invocation.phase,invocation.parent,invocation.child,invocation.actual.process)) =
      [(.forked,parent,child,child),(.executed,parent,child,child)] := by decide +kernel

theorem leaked_descriptor_before_any_actual_IO :
    leak.machine.readings = [] ∧ leak.machine.writings = [] ∧
    leak.machine.failure = none := by decide +kernel

theorem actual_leak_is_403 : ExposedSensitiveChildDescriptor (descriptorModel leak) 1 := by
  refine ⟨parent,child,leakedExposure.opening.handle,leakedExposure.resource,.read,?_,?_,?_,?_,?_⟩
  · exact ⟨leakedExposure.invocation,by decide +kernel,rfl,rfl,rfl⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · decide +kernel

theorem actual_leak_is_402 : TransmissionOfPrivateResources (privateModel leak) 1 := by
  refine ⟨child,leakedExposure.resource,?_,?_,?_⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl⟩
  · exact ⟨leakedExposure,⟨by decide +kernel,rfl⟩,rfl,rfl⟩

theorem inherited_read_succeeds_while_fresh_child_open_is_denied :
    (readRun.machine.readings.map fun reading => (reading.owner,reading.artifact.values)) =
      [(child,[42]),(parent,[42])] ∧
    FileInformationRuntime.step false filePolicy 1 readRun.machine.files (.open [10] 99) =
      .error .denied := by constructor <;> rfl

theorem repaired_exposures_are_only_authorized_fork_setup :
    repaired.machine.exposures = [repairedExposure] := by decide +kernel

theorem close_on_exec_preserves_legitimate_parent_read :
    repaired.machine.failure = none ∧
    repaired.machine.slots.map (fun slot => (slot.owner,slot.descriptor)) = [(parent,7)] ∧
    repaired.machine.readings.map (fun reading => reading.artifact.values) = [[42]] := by decide +kernel

theorem repaired_not_402 (occurrence : Nat) :
    ¬ TransmissionOfPrivateResources (privateModel repaired) occurrence := by
  rintro ⟨_,_,_,⟨exposure,⟨present,_⟩,_,untrusted⟩,_⟩
  rw [repaired_exposures_are_only_authorized_fork_setup] at present
  simp only [List.mem_singleton] at present
  subst exposure
  cases untrusted

theorem repaired_not_403 (occurrence : Nat) :
    ¬ ExposedSensitiveChildDescriptor (descriptorModel repaired) occurrence := by
  apply noUnauthorizedDescriptorCapability_excludes_403
  rintro actor descriptor resource operation ⟨exposure,⟨present,actualAt⟩,sameActor,_,sameResource,allowed⟩ denied
  rw [repaired_exposures_are_only_authorized_fork_setup] at present
  simp only [List.mem_singleton] at present
  subst exposure
  subst actor
  subst resource
  have actualOccurrence : occurrence = 0 := actualAt.symm
  subst occurrence
  cases operation with
  | read => cases denied
  | write => cases allowed

theorem close_on_fork_excludes_both_exposure_phases_and_keeps_parent_read :
    forkClosed.machine.invocations.length = 2 ∧ forkClosed.machine.exposures = [] ∧
    forkClosed.machine.readings.map (fun reading => reading.artifact.values) = [[42]] ∧
    forkClosed.machine.failure = none := by decide +kernel

theorem write_only_inheritance_really_writes_and_current_reads_use_new_snapshot :
    writeRun.machine.failure = none ∧
    writeRun.machine.writings.map (fun writing =>
      (writing.before.version,writing.before.node.body,writing.after.version,writing.after.node.body)) =
      [(1,.data [42],2,.data [99])] ∧
    writeRun.machine.readings.map (fun reading => (reading.resource.version,reading.artifact.values)) =
      [(3,[99])] ∧ writeExposure.resource.node.body = .data [42] := by decide +kernel

theorem write_only_descriptor_is_403_without_child_read :
    ExposedSensitiveChildDescriptor (descriptorModel writeRun) 1 := by
  refine ⟨parent,child,writeExposure.opening.handle,writeExposure.resource,.write,?_,?_,?_,?_,?_⟩
  · exact ⟨writeExposure.invocation,by decide +kernel,rfl,rfl,rfl⟩
  · exact ⟨writeExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨writeExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl⟩
  · exact ⟨writeExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · decide +kernel

def outsideFork : AdmittedRun := ((certifiedRun outsideForkRequest DescriptorStages.outsideFork_value
  DescriptorStages.outsideFork_evaluate).admit.toOption).get (by decide +kernel)
def outsideForkExposure : Exposure := (outsideFork.machine.exposures[0]?).get (by decide +kernel)

theorem close_on_exec_still_exposes_a_child_already_unauthorized_at_fork :
    ExposedSensitiveChildDescriptor (descriptorModel outsideFork) 0 := by
  refine ⟨parent,child,outsideForkExposure.opening.handle,outsideForkExposure.resource,.read,?_,?_,?_,?_,?_⟩
  · exact ⟨outsideForkExposure.invocation,by decide +kernel,rfl,rfl,rfl⟩
  · exact ⟨outsideForkExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨outsideForkExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl⟩
  · exact ⟨outsideForkExposure,⟨by decide +kernel,rfl⟩,rfl,rfl,rfl,rfl⟩
  · decide +kernel

theorem explicit_close_before_fork_prevents_both_exposures :
    DescriptorStages.explicitlyClosed_machine_4.exposures = [] ∧
    DescriptorStages.explicitlyClosed_machine_4.invocations.length = 2 ∧
    DescriptorStages.explicitlyClosed_machine_4.failure = none := by decide +kernel

theorem unknown_and_duplicate_metadata_are_explicit_errors :
    DescriptorStages.unknownFlags_value.error = some .unknownFlags ∧
    DescriptorStages.unknownAuthority_value.error = some .unknownAuthority ∧
    DescriptorStages.unknownResources_value.error = some .unknownResources ∧
    DescriptorStages.unknownPhase_value.error = some .unknownPhase ∧
    DescriptorStages.duplicateAuthority_value.error = some .ambiguousAuthority := by decide +kernel

theorem private_resource_checks_known_nonproduct_authority_before_current_fork :
    DescriptorStages.contradictoryPrivate_machine_2.failure = some .inconsistentPrivateAuthority ∧
    DescriptorStages.contradictoryPrivate_machine_2.invocations = [] ∧
    DescriptorStages.contradictoryPrivate_machine_2.exposures = [] := by decide +kernel

theorem process_origin_and_unsupported_operations_are_explicit_errors :
    DescriptorStages.missingOrigin_value.error = some .missingChildOrigin ∧
    DescriptorStages.sameProcess_value.error = some .sameProcess ∧
    DescriptorStages.reuse_value.error = some (.unsupportedInput .descriptorReuse) ∧
    DescriptorStages.unlink_value.error = some (.unsupportedInput .unlink) := by decide +kernel

theorem read_permission_does_not_grant_write_authority_or_mode :
    DescriptorStages.deniedWriteOpen_value.error = some .writeDenied ∧
    DescriptorStages.readModeWrite_machine_4.failure = some .descriptorModeDenied ∧
    DescriptorStages.readModeWrite_machine_4.writings = [] ∧
    DescriptorStages.readModeWrite_machine_4.pending = [.read 0 7] := by decide +kernel

theorem first_failure_retains_actual_frame_unexecuted_suffix_and_full_trace :
    DescriptorStages.partial_machine_4.failure = some .unknownSlot ∧
    DescriptorStages.partial_machine_4.failureAt = some 3 ∧
    DescriptorStages.partial_machine_4.frames.map (fun frame => frame.input) =
      [opened .read false false,.forkChild 0 1,.execChild 1,.read 1 99] ∧
    DescriptorStages.partial_machine_4.pending = [.write 1 7 (.data [99])] ∧
    DescriptorStages.partial_machine_4.writings = [] ∧
    DescriptorStages.partial_machine_4.trace =
      [.started 0 .open,.opened,.completed 0 .open,.started 1 .fork,.forked,.completed 1 .fork,
       .started 2 .exec,.executed,.completed 2 .exec,.started 3 .read,.failed .unknownSlot] := by decide +kernel

theorem actual_failure_audit_keeps_complete_prior_history (history : List Audit) :
    (execute partialRequest history).2 = history ++
      [⟨partialRequest.occurrence,summarize DescriptorStages.partial_value⟩] := by
  rw [execute_appends_complete_redacted_history,DescriptorStages.partial_evaluate]

/-- Defensive checker probes are deliberately outside actual execution. They
cannot construct an AdmittedRun, and therefore cannot produce a safe model. -/
theorem projection_checker_rejects_missing_duplicate_and_conflicting_actual_decisions :
    checkedAuthority {leak.machine with exposures := [{leakedExposure with authority := []}]} =
      .error .missingAuthority ∧
    checkedAuthority {leak.machine with exposures :=
      [{leakedExposure with authority := [(.read,false),(.read,true)]}]} = .error .ambiguousAuthority ∧
    checkedAuthority {leak.machine with exposures :=
      [{leakedExposure with authority := [(.read,false)]},
       {leakedExposure with authority := [(.read,true)]}]} = .error .contradictoryAuthority := by
  constructor
  · rfl
  · constructor <;> rfl

end CWE.DescriptorExamples
