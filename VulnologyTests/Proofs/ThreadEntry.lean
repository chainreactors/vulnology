import Vulnology.CWE.ThreadEntry

namespace VulnologyTests.Proofs.ThreadEntry

theorem case_572_resolved_product_call : (
open CWE in ∀ (t n : Prop) (method : ThreadEntry), CallsThreadRunInsteadOfStart (ThreadDispatch.observed t n method) () ↔ t ∧ n ∧ method = .run
) :=
CWE.ThreadDispatch.observed_iff

theorem case_572_start_excludes : (
open CWE in ∀ {C R : Type} {m : ThreadDispatch C R} {call : C}, m.called call = .start → ¬ CallsThreadRunInsteadOfStart m call
) :=
@CWE.ThreadDispatch.start_excludes

theorem case_572_direct_intent_and_nonthread : (
open CWE in (¬ CallsThreadRunInsteadOfStart (ThreadDispatch.observed True False .run) ()) ∧ (¬ CallsThreadRunInsteadOfStart (ThreadDispatch.observed False True .run) ())
) :=
⟨fun h => h.2.1, fun h => h.1⟩

end VulnologyTests.Proofs.ThreadEntry
