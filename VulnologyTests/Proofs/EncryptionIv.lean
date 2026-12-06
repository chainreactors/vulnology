import Vulnology.CWE.EncryptionIv

namespace VulnologyTests.Proofs.EncryptionIv

theorem case_323_actual_distinct_invocations : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} (m : EncryptionVectorUse C K P V L) c, ¬ ReusingNonceKeyPair m c c
) :=
CWE.EncryptionVectorUse.one_call

theorem case_323_different_key_boundary : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} (m : EncryptionVectorUse C K P V L) a b, (∀ k x y, m.nonceAt a k x → ¬ m.nonceAt b k y) → ¬ ReusingNonceKeyPair m a b
) :=
CWE.EncryptionVectorUse.separated_keys

theorem case_323_selected_pair : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} {m : EncryptionVectorUse C K P V L} {a b : C}, ReusingNonceKeyPair m a b → (∀ c k x y, m.nonceAt c k x → m.nonceAt c k y → x = y) → ∃ k, UseOfInvariantValueInDynamicallyChangingContext (m.pair a b k)
) :=
CWE.EncryptionVectorUse.pair_invariant

theorem case_323_approved_comparison_to_344 : (
open CWE CWE.EncryptionIV in ∀ {C K P V L E : Type} {m : EncryptionVectorUse C K P V L} {a b : C} (target : EnvironmentValueUse E V), ReusingNonceKeyPair m a b → ∀ (left right : E), left ≠ right → (target.mayVary left right ∨ target.shouldVary left right) → (∀ c k x y, m.nonceAt c k x → m.nonceAt c k y → x = y) → (∀ k v, m.nonceAt a k v → m.nonceAt b k v → target.selected left v ∧ target.selected right v ∧ ∀ env x, target.selected env x → m.nonceAt a k x ∨ m.nonceAt b k x) → UseOfInvariantValueInDynamicallyChangingContext target
) :=
CWE.EncryptionVectorUse.reuse_to_344

theorem case_323_pair_not_global_history : (
open CWE CWE.EncryptionIV in ReusingNonceKeyPair (samples (fun c => c / 2)) 0 1 ∧ ¬ UseOfInvariantValueInDynamicallyChangingContext (⟨fun c v => v = c / 2, fun _ _ => False, fun a b => a ≠ b⟩ : EnvironmentValueUse Nat Nat)
) :=
CWE.EncryptionIV.reuse_and_varied_environment

theorem case_1204_consumed_prediction_shortfall_to_330 : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} {m : EncryptionVectorUse C K P V L} {r : IVRequirements K P L} {c : C} {use : RandomUse C L}, GenerationOfWeakInitializationVector m r c → use.relies c → (∀ l, m.schemes.applied c l → (∃ k p v, m.encrypts c k p v l ∧ r.usesIV p ∧ r.shortfall k p l) → use.consumes c l ∧ ¬ use.adequate c l) → UseOfInsufficientlyRandomValues m.schemes c use
) :=
CWE.EncryptionVectorUse.weak_to_330

theorem case_1204_unique_only_no_330 : (
open CWE CWE.EncryptionIV in GenerationOfWeakInitializationVector (samples (fun c => c / 2)) uniqueOnly 0 ∧ ¬ UseOfInsufficientlyRandomValues (samples (fun c => c / 2)).schemes 0 (⟨fun _ => False,fun _ _ => True,fun _ _ => False⟩ : RandomUse Nat Unit)
) :=
CWE.EncryptionIV.unique_shortfall_without_330

end VulnologyTests.Proofs.EncryptionIv
