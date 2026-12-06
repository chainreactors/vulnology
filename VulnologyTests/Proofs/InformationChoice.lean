import Vulnology.CWE.InformationChoice

namespace VulnologyTests.Proofs.InformationChoice

theorem case_348_unused_provider : (
open CWE in ∀ {B O I P : Type} {m : InformationChoice B O I P} {b i}, (¬ m.uses b i) → ¬ UseOfLessTrustedSource m b i
) :=
by intro B O I P m b i h; exact CWE.unused_excludes_less_trusted h

theorem case_348_same_origin_only : (
open CWE in ∀ {B O I P : Type} {m : InformationChoice B O I P} {b i}, (∀ other, m.offers other i → m.origin other = m.origin b) → ¬ UseOfLessTrustedSource m b i
) :=
by intro B O I P m b i h; exact CWE.no_alternative_excludes_less_trusted h

theorem case_348_strict_assurance_order : (
open CWE in ∀ {B O I P : Type} {m : InformationChoice B O I P} {a b c i d}, m.Lower a b i d → m.Lower b c i d → m.Lower a c i d
) :=
by intro B O I P m a b c i d h k; exact CWE.InformationChoice.lower_transitive h k

theorem case_348_incomparable_assurances : (
open CWE in ∀ {B O I P : Type} {m : InformationChoice B O I P} {a b i d}, (¬ m.AtMost a b i d) → (¬ m.AtMost b a i d) → ¬ m.Lower a b i d ∧ ¬ m.Lower b a i d
) :=
by intro B O I P m a b i d h k; exact CWE.InformationChoice.incomparable h k

end VulnologyTests.Proofs.InformationChoice
