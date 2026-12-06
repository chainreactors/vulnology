import Vulnology.CWE.HtmlPageCaption
import Vulnology.CWE.InformationExposure
import Vulnology.Mod.ExceptionalHandling

namespace CWE.HTMLPage

/-- An error page can also contain sensitive information. Restrict the artifact
to the same page and require the independent content and sensitivity evidence. -/
theorem also_209 {I W M U D : Type} {g : Rendering I W M U} {i : I}
    (h : ImproperErrorPageScriptNeutralization g i) (messages : InformationInsertion I W D)
    (content : ∀ w, g.page.elements.flow.produced i w → g.errorMessage w →
      ∃ d, messages.content.SensitiveAt i w d ∧ messages.generatedError i w) :
    SensitiveErrorMessage messages i := by
  obtain ⟨_,_,_,_,w,_,changed,_,_,_,_,_,_,_,_,error⟩ := h
  obtain ⟨d,secret,generated⟩ := content w changed.1 error
  exact ⟨w,d,secret,generated⟩

/-- Error-page publication can coincide with an omitted required response to
the same condition. A dispatched message alone does not prove that omission. -/
theorem also_390 {I W M U C A : Type} {g : Rendering I W M U} {i : I}
    (h : ImproperErrorPageScriptNeutralization g i) (handling : DetectedErrorHandling I C A)
    (scope : handling.handling.inScope i) (reached : handling.handling.reached i)
    (cause : W → C → Prop)
    (origin : ∀ w, g.page.elements.flow.produced i w → g.errorMessage w → ∃ c, cause w c)
    (omitted : ∀ w c, cause w c → handling.handling.holds i c ∧ handling.isError i c ∧ handling.detected i c ∧
        handling.handling.responded i c none ∧ ¬ handling.handling.intended i c none) :
    DetectedErrorWithoutAction handling i := by
  obtain ⟨_,_,_,_,w,_,changed,_,_,_,_,_,_,_,_,error⟩ := h
  obtain ⟨c,atPage⟩ := origin w changed.1 error
  exact ⟨scope,reached,c,omitted w c atPage⟩

def publicMessages : InformationInsertion Unit String Unit where
  content := ⟨fun _ => True,fun _ w => w = "edition",fun _ _ => True,fun _ => False⟩
  generatedError _ w := w = "edition"
  writtenLog _ _ := False
  insertedDebugCode _ _ := False

theorem public_error : ImproperErrorPageScriptNeutralization changed.model () ∧ ¬ SensitiveErrorMessage publicMessages () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,⟨_,_,_,secret⟩,_⟩
  exact secret

theorem handled_error {C A : Type} (h : DetectedErrorHandling Unit C A)
    (responded : ∀ c, ¬ h.handling.responded () c none) :
    ImproperErrorPageScriptNeutralization changed.model () ∧ ¬ DetectedErrorWithoutAction h () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,c,_,_,_,noAction,_⟩
  exact responded c noAction

end CWE.HTMLPage
