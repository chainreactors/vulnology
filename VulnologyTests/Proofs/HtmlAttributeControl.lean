import Vulnology.CWE.HtmlAttributeControl

namespace VulnologyTests.Proofs.HtmlAttributeControl

theorem html_attribute_82_to_83 : (
open CWE CWE.HTMLAttribute in ∀ {I W M U S : Type} {g : Rendering I W M U S} {i}, ImproperImageAttributeScriptNeutralization g i → ImproperAttributeScriptNeutralization g i
) :=
CWE.HTMLAttribute.image_to_attribute

theorem html_attribute_83_to_79 : (
open CWE CWE.HTMLAttribute in ∀ {I W M U S : Type} {g : Rendering I W M U S} {i}, ImproperAttributeScriptNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLAttribute.to_79

theorem html_attribute_84_to_79 : (
open CWE CWE.HTMLAttribute in ∀ {I W M U S : Type} {g : Rendering I W M U S} {i}, ImproperEncodedURISchemeNeutralization g i → ImproperNeutralizationDuringWebPageGeneration g.page i
) :=
CWE.HTMLAttribute.to_79

end VulnologyTests.Proofs.HtmlAttributeControl
