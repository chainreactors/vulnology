import Vulnology.CWE.CWE584ReturnInsideFinally

namespace VulnologyTests.Proofs.CWE584ReturnInsideFinally

theorem case_584_exact_absence : (
∀ {B S : Type} (s : CWE.FinallyScope B S), ¬ CWE.ReturnInsideFinally s ↔ ∀ b ∈ s.finalizers, ∀ r ∈ s.returns, ¬ s.contains b r
) :=
@CWE.noReturnInsideFinally_iff

theorem case_584_enclosed_return : (
∀ {B S : Type} (s : CWE.FinallyScope B S) (b : B) (r : S), b ∈ s.finalizers → r ∈ s.returns → s.contains b r → CWE.ReturnInsideFinally s
) :=
by intro B S s b r block ret inside; exact ⟨b, block, r, ret, inside⟩

end VulnologyTests.Proofs.CWE584ReturnInsideFinally
