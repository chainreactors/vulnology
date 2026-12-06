import Vulnology.CWE.TypeConversionMeaning

namespace VulnologyTests.Proofs.TypeConversionMeaning

theorem case_704_to_1474_observed_conversion_contract_requires_preserving_meaning : (
open CWE in ∀ {Q S R T M : Type} (c : TypeConversion Q S R T) (out : Q → R)
  (src : Q → S → M → Prop) (dst : Q → R → M → Prop) q,
  IncorrectTypeConversion c q → (∀ r, c.calculation.produced q r → r = out q) →
  ((∀ x, src q (c.source q) x ↔ dst q (out q) x) → c.calculation.correct q (out q)) →
  NonEquivalentTransformation (c.representation out src dst) q
) :=
open CWE in fun _ _ _ _ _ => TypeConversion.incorrectConversion_implies_nonEquivalent

end VulnologyTests.Proofs.TypeConversionMeaning
