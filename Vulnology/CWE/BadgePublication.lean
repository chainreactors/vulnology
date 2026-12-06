import Vulnology.CWE.HtmlSpellingCaption

namespace CWE.HTMLSpelling

/-- A successful response can select an approved formatting element. Its actual
and intended role are both formatting. A refused request has no generated page. -/
structure Publication where
  body : String
  author : String
  reader : String
  token : Token

def Publication.model (p : Publication) : Rendering Unit String WebPageGeneration.Role String Unit :=
  let caption : WebPageGeneration.Caption := ⟨p.body,p.body,p.author,p.reader,.formatting⟩
  let page := caption.model
  { page := {page with elements := {page.elements with
      flow := {page.elements.flow with acceptable := fun _ m => m = .formatting},
      intended := fun _ o => o = some .formatting}}
    controlsThrough _ _ _ _ _ := False
    token _ := p.token }

theorem Publication.preserved (p : Publication) (kind : Mechanism) : ¬ Failure p.model kind () := by
  intro h
  apply WebPageGeneration.literal_result (g := p.model.page) (i := ()) _ (to_79 h)
  intro w o _ parsed
  exact parsed.2

inductive Outcome where
  | refused (token : Token)
  | published (page : Publication)

def Outcome.violation (out : Outcome) (kind : Mechanism) : Prop := match out with
  | .refused _ => False
  | .published page => Failure page.model kind ()

instance (out : Outcome) (kind : Mechanism) : Decidable (out.violation kind) := by
  cases out with
  | refused _ => exact isFalse id
  | published page => exact isFalse (page.preserved kind)

def Outcome.token : Outcome → Token
  | .refused t => t
  | .published p => p.token

def Outcome.publishedPage : Outcome → Bool
  | .refused _ => false
  | .published _ => true

end CWE.HTMLSpelling
