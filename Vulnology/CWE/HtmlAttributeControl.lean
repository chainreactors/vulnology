import Vulnology.Theories.Material
import Vulnology.CWE.HtmlPageBoundary

namespace CWE.HTMLAttribute

inductive Use where | uri | script | style | literal
  deriving DecidableEq, Lean.FromJson

/-- Names are HTML5 parser results, including the element and attribute namespaces. -/
structure Attribute where
  elementNamespace : String
  element : String
  attributeNamespace : String
  name : String
  use : Use
  deriving DecidableEq, Lean.FromJson

def Attribute.scripting (a : Attribute) : Prop := a.use ≠ .literal

def Attribute.image (a : Attribute) : Prop := a.elementNamespace = "html" ∧ a.element = "img"

instance (a : Attribute) : Decidable a.scripting := inferInstanceAs (Decidable (a.use ≠ .literal))
instance (a : Attribute) : Decidable a.image := inferInstanceAs (Decidable (a.elementNamespace = "html" ∧ a.element = "img"))

inductive Boundary where | anyAttribute | image | encodedScheme
  deriving DecidableEq

/-- A source contribution must control active content at this particular site.
The scheme provenance records control resulting from decoding the scheme itself. -/
structure Rendering (I W M U Site : Type) where
  page : WebPageGeneration I W M U
  controls : I → W → U → M → Site → Prop
  slot : Site → Option Attribute
  encodedExecutableScheme : I → W → Site → Prop

def Rendering.scope {I W M U S : Type} (g : Rendering I W M U S) (b : Boundary)
    (i : I) (w : W) (r : U) (m : M) : Prop :=
  ∃ s, g.controls i w r m s ∧ match b with
    | .anyAttribute => ∃ a, g.slot s = some a ∧ a.scripting
    | .image => ∃ a, g.slot s = some a ∧ a.scripting ∧ a.image
    | .encodedScheme => g.encodedExecutableScheme i w s

abbrev Failure {I W M U S : Type} (g : Rendering I W M U S) (b : Boundary) (i : I) :=
  ImproperNeutralizationDuringWebPageGeneration (g.page.restrictControl (g.scope b)) i

theorem to_79 {I W M U S : Type} {g : Rendering I W M U S} {b i} (h : Failure g b i) :
    ImproperNeutralizationDuringWebPageGeneration g.page i := WebPageGeneration.unrestrictedControl h

theorem image_to_attribute {I W M U S : Type} {g : Rendering I W M U S} {i} (h : Failure g .image i) :
    Failure g .anyAttribute i := by
  obtain ⟨scope,recv,ext,built,w,o,changed,author,reader,m,users,contrib,served,meaning,active,s,control,a,slot,use,_⟩ := h
  exact ⟨scope,recv,ext,built,w,o,changed,author,reader,m,users,contrib,served,meaning,active,s,control,a,slot,use⟩

end CWE.HTMLAttribute

namespace CWE
variable {I W M U S : Type}

abbrev ImproperImageAttributeScriptNeutralization (g : HTMLAttribute.Rendering I W M U S) (i : I) :=
  HTMLAttribute.Failure g .image i

abbrev ImproperAttributeScriptNeutralization (g : HTMLAttribute.Rendering I W M U S) (i : I) :=
  HTMLAttribute.Failure g .anyAttribute i

abbrev ImproperEncodedURISchemeNeutralization (g : HTMLAttribute.Rendering I W M U S) (i : I) :=
  HTMLAttribute.Failure g .encodedScheme i

end CWE
