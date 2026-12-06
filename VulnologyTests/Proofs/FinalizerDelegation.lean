import Vulnology.CWE.FinalizerDelegation

namespace VulnologyTests.Proofs.FinalizerDelegation

theorem case_568_omitted : (
CWE.FinalizerWithoutSuperFinalize (⟨true,[]⟩ : CWE.FinalizerDelegation Nat)
) :=
by decide

theorem case_568_resolved_parent_call : (
¬ CWE.FinalizerWithoutSuperFinalize (⟨true,[19]⟩ : CWE.FinalizerDelegation Nat)
) :=
by decide

end VulnologyTests.Proofs.FinalizerDelegation
