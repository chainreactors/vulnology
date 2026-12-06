
namespace CWE.DescriptorCounterexampleInput
open DescriptorRuntime DescriptorExamples
/-- Original inputs only: the read observes the same live descriptor after a
real authorized write changed the store. No caller supplies a machine. -/
def staleRequest : Request := request
  [opened .readWrite false false,.forkChild 0 1,.execChild 1,
   .write 1 7 (.data [99]),.read 0 7]
end CWE.DescriptorCounterexampleInput
