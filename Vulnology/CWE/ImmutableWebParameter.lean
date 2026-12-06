import Vulnology.CWE.AssumedConstant

namespace CWE

/-- CWE-472. Verification admits the externally supplied change at a web
input. Persistence and downstream consequences have separate evidence. -/
structure WebParameter (Input Value : Type) where
  element : AssumedConstant Input Value
  web : Prop
  external : Prop
  supplied : Input → Option Value
  admitted : Input → Option Value

def ExternalControlOfAssumedImmutableWebParameter (m : WebParameter I V) : Prop :=
  m.web ∧ m.external ∧ m.element.changed (fun i v => m.supplied i = some v ∧ m.admitted i = some v)

/-- A consequence described for custom cookies: the changed value determines the
setting used in a critical operation. Compare the same operation and context
using the issued value, so a coincidental match cannot establish reliance. -/
def WebParameter.cookieReliance (m : WebParameter I V) (cookie critical : Prop)
    (reference selected : I → Option V) : Prop :=
  m.web ∧ m.external ∧ cookie ∧ critical ∧ m.element.changed (fun i v =>
    m.supplied i = some v ∧ m.admitted i = some v ∧ reference i = some m.element.original ∧ selected i = some v)

theorem WebParameter.of_cookieReliance {m : WebParameter I V} {cookie critical : Prop} {reference selected}
    (h : m.cookieReliance cookie critical reference selected) : ExternalControlOfAssumedImmutableWebParameter m := by
  obtain ⟨web,ext,_,_,fixed,i,v,feasible,⟨supplied,admitted,_⟩,ne⟩ := h
  exact ⟨web,ext,fixed,i,v,feasible,⟨supplied,admitted⟩,ne⟩

theorem WebParameter.verified {m : WebParameter I V}
    (sound : ∀ i v, m.element.feasible i → m.admitted i = some v → v = m.element.original) :
    ¬ ExternalControlOfAssumedImmutableWebParameter m :=
  fun h => AssumedConstant.preserves (fun i v feasible accepted => sound i v feasible accepted.2) h.2.2

end CWE
