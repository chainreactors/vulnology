import Vulnology.CWE.LayoutInteraction

namespace VulnologyTests.Proofs.LayoutInteraction

theorem case_188_integrated_components : (
open CWE in ∀ {L C E B : Type} {u : LayoutUse L} {m : ComponentInteraction C E B} {c left right b}, RelianceOnDataMemoryLayout u → m.inScope c → left ≠ right → m.integrates c left right → m.independentlyCorrect c left → m.independentlyCorrect c right → (u.reliesOn → m.produces c left right b) → (m.correct c left right b → u.assumes u.actual) → ImproperInteraction m c
) :=
@CWE.LayoutUse.integration

end VulnologyTests.Proofs.LayoutInteraction
