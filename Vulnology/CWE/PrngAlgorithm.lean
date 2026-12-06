import Vulnology.CWE.RandomScheme

namespace CWE

/-- An assessment is scoped to an actual producer and its version. The security
role applies to the use of that producer's output at the selected site. -/
structure PrngContext (Site Algorithm : Type) where
  securityUse : Site → Algorithm → Prop
  pseudorandom : Algorithm → Prop
  lacksCryptoStrength : Algorithm → Prop

def PrngContext.weakUse (a : PrngContext S A) (s : S) (g : A) :=
  a.securityUse s g ∧ a.pseudorandom g ∧ a.lacksCryptoStrength g

def UseOfCryptographicallyWeakPrng (m : RandomScheme S A) (s : S) (a : PrngContext S A) :=
  m.Failure s (a.weakUse s)

/-- The parent concerns the law actually consumed by the security operation.
The implementation review alone does not establish a particular output law. -/
theorem PrngContext.to_random_use {m : RandomScheme S A} {s : S} {a : PrngContext S A}
    {output : RandomScheme S L} {use : RandomUse S L} {generated : A → L → Prop}
    (bad : UseOfCryptographicallyWeakPrng m s a) (relies : use.relies s)
    (produces : ∀ g, m.applied s g → a.weakUse s g → output.Failure s (generated g))
    (effect : ∀ g law, m.applied s g → a.weakUse s g → output.applied s law → generated g law →
      use.consumes s law ∧ ¬ use.adequate s law) : UseOfInsufficientlyRandomValues output s use := by
  obtain ⟨g, applied, weak⟩ := bad
  exact RandomScheme.securityUse_of_failure (produces g applied weak) relies
    (fun law => effect g law applied weak)

theorem PrngContext.routine {m : RandomScheme S A} {s : S} {a : PrngContext S A}
    (ordinary : ∀ g, m.applied s g → ¬ a.securityUse s g) : ¬ UseOfCryptographicallyWeakPrng m s a := by
  rintro ⟨g, used, security, _, _⟩
  exact ordinary g used security

theorem PrngContext.adequate_result {m : RandomScheme S A} {s : S} {a : PrngContext S A}
    (bad : UseOfCryptographicallyWeakPrng m s a) (output : RandomScheme S L) (use : RandomUse S L)
    (adequate : ∀ law, output.applied s law → use.consumes s law → use.adequate s law) :
    UseOfCryptographicallyWeakPrng m s a ∧ ¬ UseOfInsufficientlyRandomValues output s use := by
  refine ⟨bad, ?_⟩
  rintro ⟨law, applied, _, consumed, insufficient⟩
  exact insufficient (adequate law applied consumed)

end CWE
