import Vulnology.CWE.UninitializedPointerExecution
import Vulnology.CWE.Initialization

namespace VulnologyTests.Proofs.UninitializedPointerExecution__Initialization

theorem uninitialized_pointer_canonical_actual_use : (
open CWE CWE.InitializationProtocol CWE.InitializationExamples in AccessOfUninitializedPointer rawContext.model (fun target => target = cell) rawUse
) :=
by exact CWE.InitializationProtocol.UseContext.uninitializedPointer_of_knownState CWE.InitializationExamples.rawContext _ rfl (object := CWE.InitializationExamples.object) (resource := CWE.InitializationExamples.resource) (settings := CWE.InitializationExamples.scalarSpecification) rfl rfl

end VulnologyTests.Proofs.UninitializedPointerExecution__Initialization
