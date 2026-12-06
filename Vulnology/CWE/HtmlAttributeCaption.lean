import Vulnology.Theories.Material
import Vulnology.CWE.HtmlAttributeControl
import Vulnology.CWE.PageCaption

namespace CWE.HTMLAttribute
open WebPageGeneration

inductive URIOrigin where | scheme | path | query | literal
  deriving DecidableEq, Lean.FromJson

/-- One reader site, independently bound to a page and input. An encoded
query or path yields no evidence that decoding contributed scheme syntax. -/
structure Assessment where
  caption : Caption
  sitePage : String
  slot : Option Attribute
  activeAtSite : Bool
  uri : Option URIOrigin
  executableScheme : Bool

def Assessment.model (a : Assessment) : Rendering Unit String Role String Unit where
  page := a.caption.model
  controls _ w r m _ := w = a.sitePage ∧ r = a.caption.reader ∧ m = .activeContent ∧ a.activeAtSite = true
  slot _ := a.slot
  encodedExecutableScheme _ _ _ := a.uri = some .scheme ∧ a.executableScheme = true

def Assessment.qualifies (a : Assessment) : Boundary → Prop
  | .anyAttribute => ∃ slot ∈ a.slot, slot.scripting
  | .image => ∃ slot ∈ a.slot, slot.scripting ∧ slot.image
  | .encodedScheme => a.uri = some .scheme ∧ a.executableScheme = true

instance (a : Assessment) (b : Boundary) : Decidable (a.qualifies b) := by
  cases b <;> unfold Assessment.qualifies <;> infer_instance

private theorem qualification (a : Assessment) (b : Boundary) (w r : String) (m : Role) :
    a.model.scope b () w r m ↔
      (w = a.sitePage ∧ r = a.caption.reader ∧ m = .activeContent ∧ a.activeAtSite = true) ∧ a.qualifies b := by
  cases b <;> cases h : a.slot <;> simp [Rendering.scope,Assessment.model,Assessment.qualifies,h]

theorem Assessment.failure_iff (a : Assessment) (b : Boundary) :
    Failure a.model b () ↔ a.caption.violation ∧ a.caption.generated = a.sitePage ∧
      a.activeAtSite = true ∧ a.qualifies b := by
  constructor
  · intro h
    refine ⟨to_79 h,?_⟩
    obtain ⟨_,_,_,_,w,_,changed,_,r,m,_,_,_,_,_,site⟩ := h
    obtain ⟨⟨same,_,_,enabled⟩,qualifies⟩ := (qualification a b w r m).mp site
    exact ⟨changed.1.symm.trans same,enabled,qualifies⟩
  · rintro ⟨⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,atReader⟩,same,enabled,qualifies⟩
    refine ⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,atReader,?_⟩
    exact (qualification a b w r m).mpr ⟨⟨changed.1.trans same,atReader.2.1,atReader.2.2,enabled⟩,qualifies⟩

instance (a : Assessment) (b : Boundary) : Decidable (Failure a.model b ()) :=
  decidable_of_iff _ (a.failure_iff b).symm

def imageURI : Attribute := ⟨"html","img","","src",.uri⟩
def linkURI : Attribute := ⟨"html","a","","href",.uri⟩

/-- Abstract role and provenance labels only. -/
def changed : Assessment := ⟨⟨"edition","edition","writer","reader",.activeContent⟩,"edition",some imageURI,true,some .scheme,true⟩

end CWE.HTMLAttribute
