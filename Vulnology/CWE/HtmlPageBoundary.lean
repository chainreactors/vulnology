import Vulnology.CWE.WebPageGeneration

namespace CWE.WebPageGeneration

/-- Specialize browser control for the very input, page, reader and meaning
which witness the parent. Two different deliveries cannot satisfy one finding. -/
def restrictControl {I W M U : Type} (g : WebPageGeneration I W M U)
    (condition : I → W → U → M → Prop) : WebPageGeneration I W M U :=
  { g with browserControl := fun i w r m => g.browserControl i w r m ∧ condition i w r m }

theorem unrestrictedControl {I W M U : Type} {g : WebPageGeneration I W M U} {i}
    {p : I → W → U → M → Prop} (h : ImproperNeutralizationDuringWebPageGeneration (g.restrictControl p) i) :
    ImproperNeutralizationDuringWebPageGeneration g i := by
  obtain ⟨scope,recv,ext,built,w,o,changed,a,r,m,users,contrib,served,meaning,active,_⟩ := h
  exact ⟨scope,recv,ext,built,w,o,changed,a,r,m,users,contrib,served,meaning,active⟩

end CWE.WebPageGeneration

namespace CWE.HTMLPage

inductive Boundary where | tagSyntax | errorMessage
  deriving DecidableEq

/-- Tag syntax belongs to the actual input contribution and parser interpretation.
An error page is an error-message response for the page being delivered. -/
structure Rendering (I W M U : Type) where
  page : WebPageGeneration I W M U
  tagSyntax : I → W → U → M → Prop
  errorMessage : W → Prop

def Rendering.condition {I W M U : Type} (g : Rendering I W M U) :
    Boundary → I → W → U → M → Prop
  | .tagSyntax => g.tagSyntax
  | .errorMessage => fun _ w _ _ => g.errorMessage w

abbrev Failure {I W M U : Type} (g : Rendering I W M U) (b : Boundary) (i : I) :=
  ImproperNeutralizationDuringWebPageGeneration (g.page.restrictControl (g.condition b)) i

theorem to_79 {I W M U : Type} {g : Rendering I W M U} {b i} (h : Failure g b i) :
    ImproperNeutralizationDuringWebPageGeneration g.page i := WebPageGeneration.unrestrictedControl h

end CWE.HTMLPage

namespace CWE
variable {I W M U : Type}

abbrev ImproperScriptRelatedHTMLTagNeutralization (g : HTMLPage.Rendering I W M U) (i : I) :=
  HTMLPage.Failure g .tagSyntax i

abbrev ImproperErrorPageScriptNeutralization (g : HTMLPage.Rendering I W M U) (i : I) :=
  HTMLPage.Failure g .errorMessage i

end CWE
