import Vulnology.CWE.HtmlPageBoundary

namespace VulnologyTests.Proofs.HtmlPageBoundary

theorem html_page_80_to_79 : (
open CWE CWE.HTMLPage in ∀ {I W M U : Type} {g : Rendering I W M U} {i}, ImproperScriptRelatedHTMLTagNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLPage.to_79

theorem html_page_81_to_79 : (
open CWE CWE.HTMLPage in ∀ {I W M U : Type} {g : Rendering I W M U} {i}, ImproperErrorPageScriptNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLPage.to_79

end VulnologyTests.Proofs.HtmlPageBoundary
