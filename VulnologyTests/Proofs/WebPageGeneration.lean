import Vulnology.CWE.WebPageGeneration

namespace VulnologyTests.Proofs.WebPageGeneration

theorem case_79_to_74 : (
open CWE CWE.WebPageGeneration in ∀ {I W M U : Type} (g : WebPageGeneration I W M U) (i : I), ImproperNeutralizationDuringWebPageGeneration g i → DownstreamInjection g.elements i
) :=
by intros; apply CWE.WebPageGeneration.to_downstream <;> assumption

theorem case_79_literal_result : (
open CWE CWE.WebPageGeneration in ∀ {I W M U : Type} (g : WebPageGeneration I W M U) (i : I), (∀ w o, g.elements.flow.produced i w → g.elements.flow.interpret w o → g.elements.intended i o) → ¬ ImproperNeutralizationDuringWebPageGeneration g i
) :=
by intro I W M U g i safe; exact CWE.WebPageGeneration.literal_result safe

end VulnologyTests.Proofs.WebPageGeneration
