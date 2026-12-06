import Vulnology.CWE.HtmlPageBoundary
import Vulnology.CWE.PageCaption

namespace CWE.HTMLPage
open WebPageGeneration

structure Assessment where
  caption : Caption
  tagPage : Option String
  errorPage : Option String

def Assessment.atBoundary (a : Assessment) : Boundary → Option String
  | .tagSyntax => a.tagPage
  | .errorMessage => a.errorPage

def Assessment.model (a : Assessment) : Rendering Unit String Role String where
  page := a.caption.model
  tagSyntax _ w _ _ := a.tagPage = some w
  errorMessage w := a.errorPage = some w

instance (a : Assessment) : Decidable (ImproperNeutralizationDuringWebPageGeneration a.model.page ()) :=
  inferInstanceAs (Decidable a.caption.violation)

private theorem condition_iff (a : Assessment) (b : Boundary) (w r : String) (m : Role) :
    a.model.condition b () w r m ↔ a.atBoundary b = some w := by cases b <;> rfl

theorem Assessment.failure_iff (a : Assessment) (b : Boundary) :
    Failure a.model b () ↔ a.caption.violation ∧ a.atBoundary b = some a.caption.generated := by
  constructor
  · intro h
    refine ⟨to_79 h,?_⟩
    obtain ⟨_,_,_,_,w,_,⟨made,_,_,_⟩,_,r,m,_,_,_,_,_,site⟩ := h
    exact made ▸ (condition_iff a b w r m).mp site
  · rintro ⟨⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,active⟩,site⟩
    refine ⟨scope,recv,ext,built,w,o,changed,author,r,m,users,contrib,served,meaning,active,?_⟩
    exact (condition_iff a b w r m).mpr (changed.1.symm ▸ site)

instance (a : Assessment) (b : Boundary) : Decidable (Failure a.model b ()) :=
  decidable_of_iff _ (a.failure_iff b).symm

/-- Semantic roles only. There is no executable page or script in this witness. -/
def changed : Assessment :=
  ⟨⟨"edition","edition","writer","reader",.activeContent⟩,some "edition",some "edition"⟩

end CWE.HTMLPage
