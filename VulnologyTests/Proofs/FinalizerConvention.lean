import Vulnology.CWE.FinalizerConvention

namespace VulnologyTests.Proofs.FinalizerConvention

theorem case_586_approved_convention : (
open CWE in ∀ {S : Type} (a : Conventions.Assessment (FinalizerCalls S) S Empty), FinalizerCalls.convention ∈ a.approved → ExplicitCallToFinalize a.artifact → InsufficientAdherenceToConventions a
) :=
@CWE.FinalizerCalls.approved

theorem case_586_without_convention : (
open CWE in ∃ m : FinalizerCalls Nat, ExplicitCallToFinalize m ∧ ¬ InsufficientAdherenceToConventions (⟨m, .sourceCode, []⟩ : Conventions.Assessment _ Nat Empty)
) :=
CWE.FinalizerCalls.without_convention

end VulnologyTests.Proofs.FinalizerConvention
