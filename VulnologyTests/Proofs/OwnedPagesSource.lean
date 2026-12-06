import Vulnology.CWE.OwnedPagesSource

namespace VulnologyTests.Proofs.OwnedPagesSource

theorem owned_pages_exhaustive_inputs : (
∀ (e : CWE.OwnedPages.Python.Evidence) (a b : Bool), ∃ t ∈ e.trials, (t.first,t.second) = (a,b)
) :=
CWE.OwnedPages.Python.Evidence.has_trial

end VulnologyTests.Proofs.OwnedPagesSource
