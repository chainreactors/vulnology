import Vulnology.CWE.HtmlErrorPageRelations

namespace VulnologyTests.Proofs.HtmlErrorPageRelations

theorem html_page_can_also_be_209 : (
open CWE CWE.HTMLPage in ∀ {I W M U D : Type} {g : Rendering I W M U} {i : I}, ImproperErrorPageScriptNeutralization g i → ∀ m : InformationInsertion I W D, (∀ w, g.page.elements.flow.produced i w → g.errorMessage w → ∃ d, m.content.SensitiveAt i w d ∧ m.generatedError i w) → SensitiveErrorMessage m i
) :=
CWE.HTMLPage.also_209

theorem html_page_can_also_be_390 : (
open CWE CWE.HTMLPage in ∀ {I W M U C A : Type} {g : Rendering I W M U} {i : I}, ImproperErrorPageScriptNeutralization g i → ∀ h : DetectedErrorHandling I C A, h.handling.inScope i → h.handling.reached i → ∀ cause : W → C → Prop, (∀ w, g.page.elements.flow.produced i w → g.errorMessage w → ∃ c, cause w c) → (∀ w c, cause w c → h.handling.holds i c ∧ h.isError i c ∧ h.detected i c ∧ h.handling.responded i c none ∧ ¬ h.handling.intended i c none) → DetectedErrorWithoutAction h i
) :=
CWE.HTMLPage.also_390

theorem html_page_public_error : (
open CWE CWE.HTMLPage in ImproperErrorPageScriptNeutralization changed.model () ∧ ¬ SensitiveErrorMessage publicMessages ()
) :=
CWE.HTMLPage.public_error

theorem html_page_handled_error : (
open CWE CWE.HTMLPage in ∀ {C A : Type} (h : DetectedErrorHandling Unit C A), (∀ c, ¬ h.handling.responded () c none) → ImproperErrorPageScriptNeutralization changed.model () ∧ ¬ DetectedErrorWithoutAction h ()
) :=
CWE.HTMLPage.handled_error

end VulnologyTests.Proofs.HtmlErrorPageRelations
