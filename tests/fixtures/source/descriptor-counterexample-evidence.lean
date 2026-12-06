
namespace DescriptorCounterexample
open CWE CWE.DescriptorRuntime CWE.DescriptorExamples CWE.DescriptorStages CWE.DescriptorReplayEvidence
def retained : EStateM.Result Failure Machine Unit → Machine
  | .ok _ machine => machine
  | .error _ machine => machine
def error : EStateM.Result Failure Machine Unit → Option Failure
  | .ok _ _ => none
  | .error reason _ => some reason
def flags (actual : EStateM.Result Failure Machine Unit) : List Flags :=
  (retained actual).slots.map Slot.flags
def slots (actual : EStateM.Result Failure Machine Unit) : List (Nat × Nat) :=
  (retained actual).slots.map fun slot => (slot.owner.reference,slot.descriptor)
def invocations (actual : EStateM.Result Failure Machine Unit) : Nat :=
  (retained actual).invocations.length
def readings (actual : EStateM.Result Failure Machine Unit) : List FileInformationRuntime.Body :=
  (retained actual).readings.map fun reading => reading.artifact.body
theorem source_success (processContext : ProcessInformationRuntime.ProcessContext)
    (context : DescriptorRuntime.Context) (input : Input) (index : Nat)
    (rest : List (Input × Nat)) (before after : Machine)
    (healthy : before.failure = none)
    (actual : SourceDescriptor.dispatch processContext context index input {before with
      pending := rest.map Prod.fst,trace := before.trace ++ [.started index input.kind]} = .ok () after) :
    SourceDescriptor.runIndexed processContext context ((input,index) :: rest) before =
      SourceDescriptor.runIndexed processContext context rest (framedSuccess before input index after) := by
  simp only [healthy] at actual
  simp only [SourceDescriptor.runIndexed,healthy,actual,framedSuccess]
end DescriptorCounterexample
