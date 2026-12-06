import Vulnology.CWE.StackReturnBoundary

namespace VulnologyTests.Proofs.StackReturnBoundary

theorem case_562_reuse_without_dereference : (
open CWE CWE.ResourceTrace CWE.FrameReturn.Examples in ReturnOfStackVariableAddress callee () ∧ (history records).lifetimeEnded 0 ⟨1,by decide⟩ ∧ recordAt records ⟨3,by decide⟩ = .allocate 1 8 ∧ ¬ OperationAfterRelease (history records) 0 ⟨3,by decide⟩ ∧ ¬ ExpiredPointerDereference (pointers records) 0 ⟨3,by decide⟩
) :=
CWE.FrameReturn.Examples.ignored_reuse

end VulnologyTests.Proofs.StackReturnBoundary
