import Vulnology.CWE.PrngAlgorithm

namespace VulnologyTests.Proofs.PrngAlgorithm

theorem case_338_to_330 : (
open CWE in ∀ {S A L : Type} {m : RandomScheme S A} {s : S} {a : PrngContext S A} {output : RandomScheme S L} {use : RandomUse S L} {generated : A → L → Prop}, UseOfCryptographicallyWeakPrng m s a → use.relies s → (∀ g, m.applied s g → a.weakUse s g → output.Failure s (generated g)) → (∀ g law, m.applied s g → a.weakUse s g → output.applied s law → generated g law → use.consumes s law ∧ ¬ use.adequate s law) → UseOfInsufficientlyRandomValues output s use
) :=
@CWE.PrngContext.to_random_use

theorem case_338_ordinary_use : (
open CWE in ∀ {S A : Type} {m : RandomScheme S A} {s : S} {a : PrngContext S A}, (∀ g, m.applied s g → ¬ a.securityUse s g) → ¬ UseOfCryptographicallyWeakPrng m s a
) :=
@CWE.PrngContext.routine

theorem case_338_adequate_output : (
open CWE in ∀ {S A L : Type} {m : RandomScheme S A} {s : S} {a : PrngContext S A}, UseOfCryptographicallyWeakPrng m s a → ∀ (output : RandomScheme S L) (use : RandomUse S L), (∀ law, output.applied s law → use.consumes s law → use.adequate s law) → UseOfCryptographicallyWeakPrng m s a ∧ ¬ UseOfInsufficientlyRandomValues output s use
) :=
@CWE.PrngContext.adequate_result

theorem case_338_weak_producer_used : (
open CWE in UseOfCryptographicallyWeakPrng (.observed true) () (⟨fun _ _ => True, fun g => g = true, fun g => g = true⟩ : PrngContext Unit Bool)
) :=
⟨true, rfl, trivial, rfl, rfl⟩

theorem case_338_other_producer_used : (
open CWE in ¬ UseOfCryptographicallyWeakPrng (.observed false) () (⟨fun _ _ => True, fun g => g = true, fun g => g = true⟩ : PrngContext Unit Bool)
) :=
by rintro ⟨_, rfl, _, pseudo, _⟩; cases pseudo

theorem case_338_strong_prng : (
open CWE in ¬ UseOfCryptographicallyWeakPrng (.observed ()) () (⟨fun _ _ => True, fun _ => True, fun _ => False⟩ : PrngContext Unit Unit)
) :=
fun ⟨_, _, _, _, weak⟩ => weak

theorem case_338_not_a_prng : (
open CWE in ¬ UseOfCryptographicallyWeakPrng (.observed ()) () (⟨fun _ _ => True, fun _ => False, fun _ => True⟩ : PrngContext Unit Unit)
) :=
fun ⟨_, _, _, pseudo, _⟩ => pseudo

theorem case_338_concrete_adequate_output : (
open CWE in UseOfCryptographicallyWeakPrng (.observed true) () (⟨fun _ _ => True, fun g => g = true, fun g => g = true⟩ : PrngContext Unit Bool) ∧ ¬ UseOfInsufficientlyRandomValues (.observed ()) () (⟨fun _ => True, fun _ _ => True, fun _ _ => True⟩ : RandomUse Unit Unit)
) :=
⟨⟨true, rfl, trivial, rfl, rfl⟩, fun ⟨_, _, _, _, bad⟩ => bad trivial⟩

end VulnologyTests.Proofs.PrngAlgorithm
