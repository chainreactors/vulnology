import Vulnology.CWE.ExplicitFinalization

namespace VulnologyTests.Proofs.ExplicitFinalization

theorem case_586_external_sites : (
open CWE in ∀ {S : Type} (m : FinalizerCalls S), m.externalSites ≠ [] ↔ ExplicitCallToFinalize m
) :=
@CWE.FinalizerCalls.external_iff

theorem case_586_internal_call : (
open CWE in ∀ {S : Type} (site : S), ¬ ExplicitCallToFinalize ⟨true, [site]⟩
) :=
@CWE.FinalizerCalls.internal_call

end VulnologyTests.Proofs.ExplicitFinalization
