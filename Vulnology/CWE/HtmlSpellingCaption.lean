import Vulnology.CWE.HtmlSpelling
import Vulnology.CWE.PageCaption

namespace CWE.HTMLSpelling
open WebPageGeneration

structure Assessment where
  caption : Caption
  sitePage : String
  controlsThroughToken : Bool
  token : Token

def Assessment.model (a : Assessment) : Rendering Unit String Role String Unit where
  page := a.caption.model
  controlsThrough _ w _ _ _ := w = a.sitePage ∧ a.controlsThroughToken = true
  token _ := a.token

theorem Assessment.failure_iff (a : Assessment) (kind : Mechanism) :
    Failure a.model kind () ↔ a.caption.violation ∧ a.caption.generated = a.sitePage ∧
      a.controlsThroughToken = true ∧ a.token.matches kind = true := by
  constructor
  · intro h
    refine ⟨to_79 h,?_⟩
    obtain ⟨_,_,_,_,_,_,changed,_,_,_,_,_,_,_,_,_,⟨occurs,control⟩,shape⟩ := h
    exact ⟨changed.1.symm.trans occurs,control,shape⟩
  · rintro ⟨⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,active⟩,occurs,control,shape⟩
    exact ⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,active,(),
      ⟨changed.1.trans occurs,control⟩,shape⟩

instance (a : Assessment) (kind : Mechanism) : Decidable (Failure a.model kind ()) :=
  decidable_of_iff _ (a.failure_iff kind).symm

/-- Abstract token units and reader roles, without concrete script spellings. -/
def changed (t : Token) : Assessment := ⟨⟨"page","page","writer","reader",.activeContent⟩,"page",true,t⟩
def doubledToken : Token := ⟨[1,2,2,3],.pair [1] 2 [3]⟩
def internalToken : Token := ⟨[1,4,5,3],.internal .tag [1] [4,5] [3] true⟩
def alternateToken : Token := ⟨[7,8],.alternative [1,3] (some 9) (some 9)⟩

end CWE.HTMLSpelling
