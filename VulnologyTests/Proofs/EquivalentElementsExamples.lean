import VulnologyExamples.EquivalentElementsExamples

namespace VulnologyTests.Proofs.EquivalentElementsExamples

theorem case_76_missed_alternate : (
open CWE CWE.EquivalentElements CWE.EquivalentElements.Captions CWE.EquivalentElements.Captions.Examples in ordinary.violation
) :=
CWE.EquivalentElements.Captions.Examples.fails

theorem case_76_different_roles : (
open CWE CWE.EquivalentElements CWE.EquivalentElements.Captions CWE.EquivalentElements.Captions.Examples in ¬ {ordinary with second := {ordinary.second with baseline := some .emphasis}}.violation
) :=
CWE.EquivalentElements.Captions.Examples.different_roles

theorem case_76_both_neutralized : (
open CWE CWE.EquivalentElements CWE.EquivalentElements.Captions CWE.EquivalentElements.Captions.Examples in ¬ {ordinary with second := {ordinary.second with after := none, visible := "__leaf__"}}.violation
) :=
CWE.EquivalentElements.Captions.Examples.both_plain

theorem case_76_neither_neutralized : (
open CWE CWE.EquivalentElements CWE.EquivalentElements.Captions CWE.EquivalentElements.Captions.Examples in ¬ {ordinary with first := {ordinary.first with after := some .strong, visible := "leaf"}}.violation
) :=
CWE.EquivalentElements.Captions.Examples.both_controls

theorem case_76_without_75 : (
open CWE CWE.EquivalentElements CWE.EquivalentElements.Captions CWE.EquivalentElements.Captions.Examples in ordinary.violation ∧ ¬ (FailureToSanitizeIntoDataPlane ordinary.model.filter false ∨ FailureToSanitizeIntoDataPlane ordinary.model.filter true)
) :=
CWE.EquivalentElements.Captions.Examples.internal_pair

end VulnologyTests.Proofs.EquivalentElementsExamples
