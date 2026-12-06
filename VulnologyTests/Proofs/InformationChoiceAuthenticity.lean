import Vulnology.CWE.InformationChoiceAuthenticity

namespace VulnologyTests.Proofs.InformationChoiceAuthenticity

theorem case_348_conditional_authenticity : (
open CWE in ∀ {B O I P R : Type} (m : InformationChoice B O I P) (auth : DataAuthenticity R) (receipt : B → I → R) {b i}, UseOfLessTrustedSource m b i → auth.verification.site.inScope (receipt b i) → auth.verification.site.mustValidate (receipt b i) → (m.uses b i → auth.verification.site.received (receipt b i) ∧ auth.accepts (receipt b i)) → (∀ other d, m.origin b ≠ m.origin other → m.offers other i → m.Lower b other i d → auth.verification.site.check (receipt b i) = none) → ¬ auth.valid (receipt b i) → auth.rejectedWithAdequateVerification (receipt b i) → InsufficientVerificationOfDataAuthenticity auth (receipt b i)
) :=
by intro B O I P R m auth receipt b i w s req used omitted bad repaired; exact CWE.InformationChoice.omitted_origin_check m auth receipt w s req used omitted bad repaired

theorem case_348_genuine_lower_source : (
open CWE in ∃ (m : InformationChoice Bool Bool Unit Unit) (auth : DataAuthenticity Unit), UseOfLessTrustedSource m false () ∧ auth.accepts () ∧ auth.valid () ∧ ¬ InsufficientVerificationOfDataAuthenticity auth ()
) :=
CWE.InformationChoice.genuine_lower_source

end VulnologyTests.Proofs.InformationChoiceAuthenticity
