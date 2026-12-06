import Vulnology.CWE.ReleaseCallTransfer

namespace VulnologyTests.Proofs.ReleaseCallTransfer

theorem case_1341_single_operation_context : (
∀ {R T : Type} (c : CWE.ReleaseCalls R T) (r : R) (last : T) (onceOnly : R → Prop), CWE.MultipleOperationsInSingleOperationContext (c.context last onceOnly) r () last ↔ onceOnly r ∧ CWE.MultipleReleasesOfSameResourceOrHandle c r last
) :=
@CWE.repeatedRelease_context_iff

theorem case_415_release_call_binding : (
∀ {R T A : Type} {m : CWE.MemoryManagement R T A} (c : CWE.ReleaseCalls R T) {r : R} {last : T}, CWE.DoubleFree m r last → (∀ t a, m.freeCall r t a → c.attempted r t) → (∀ first a, m.freeCall r first a → m.freeCall r last a → m.release.history.before first last → c.SinceOpen r first last) → CWE.MultipleReleasesOfSameResourceOrHandle c r last
) :=
@CWE.doubleFree_with_callBinding_implies_repeatedRelease

end VulnologyTests.Proofs.ReleaseCallTransfer
