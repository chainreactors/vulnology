import Vulnology.CWE.EquivalentSpecialElements

namespace VulnologyTests.Proofs.EquivalentSpecialElements

theorem case_76_reverse_observations : (
open CWE CWE.EquivalentElements in ∀ {I W M E K R : Type} {m : EquivalentElements I W M E K R} {a b : I × E}, ImproperNeutralizationOfEquivalentSpecialElements m a b → ImproperNeutralizationOfEquivalentSpecialElements m b a
) :=
@CWE.EquivalentElements.swap

theorem case_76_different_contexts : (
open CWE CWE.EquivalentElements in ∀ {I W M E K R : Type} {m : EquivalentElements I W M E K R} {a b : I × E}, m.context a.1 ≠ m.context b.1 → ¬ ImproperNeutralizationOfEquivalentSpecialElements m a b
) :=
@CWE.EquivalentElements.distinct_contexts

theorem case_76_to_75 : (
open CWE CWE.EquivalentElements in ∀ {I W M E K R : Type} {m : EquivalentElements I W M E K R} {a b : I × E}, ImproperNeutralizationOfEquivalentSpecialElements m a b → m.filter.contributes a.1 a.2 → m.filter.dataOnly a.1 a.2 → m.filter.contributes b.1 b.2 → m.filter.dataOnly b.1 b.2 → FailureToSanitizeIntoDataPlane m.filter a.1 ∨ FailureToSanitizeIntoDataPlane m.filter b.1
) :=
@CWE.EquivalentElements.to_75

end VulnologyTests.Proofs.EquivalentSpecialElements
