import Vulnology.CWE.XmlReferences

namespace CWE.XmlReferences

inductive Impact where
  | readLocalResource | includedLocalResource | exposedFile | excessiveConsumption | outboundRequest | suppliedContent
  deriving DecidableEq

/-- A downstream effect is a separate observation attributed to the same
admitted DTD. An out-of-sphere reference grants no assumption about it. -/
def subsequent (m : Model R U D O) (r : R) (observed : R → D → Impact → Prop) (impact : Impact) :=
  ∃ uri doc, m.openDTD r uri doc ∧ observed r doc impact

theorem no_subsequent {m : Model R U D O} {r : R} (observed : R → D → Impact → Prop) (k : Impact)
    (absent : ∀ doc, ¬ observed r doc k) : ¬ subsequent m r observed k := by
  rintro ⟨_,doc,_,event⟩
  exact absent doc event

end CWE.XmlReferences
