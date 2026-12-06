import Vulnology.CWE.HtmlSpelling

namespace VulnologyTests.Proofs.HtmlSpelling

theorem html_spelling_85_to_79 : (
open CWE CWE.HTMLSpelling in ∀ {I W M U O : Type} {g : Rendering I W M U O} {i}, ImproperDoubledCharacterScriptNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLSpelling.to_79

theorem html_spelling_86_to_79 : (
open CWE CWE.HTMLSpelling in ∀ {I W M U O : Type} {g : Rendering I W M U O} {i}, ImproperWebIdentifierCharacterNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLSpelling.to_79

theorem html_spelling_87_to_79 : (
open CWE CWE.HTMLSpelling in ∀ {I W M U O : Type} {g : Rendering I W M U O} {i}, ImproperAlternateScriptSyntaxNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLSpelling.to_79

end VulnologyTests.Proofs.HtmlSpelling
