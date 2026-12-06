import Vulnology.CWE.StrutsForms

namespace CWE
open Struts

variable {S K F : Type}

def StrutsFormFieldWithoutValidator (b : Binding S K F) (field : F) : Prop :=
  field ∈ b.properties ∧ ¬ ∃ v ∈ b.candidates, v.name = b.key ∧ field ∈ v.checks

theorem Struts.checked_property {b : Binding S K F} {field : F} {v : Form S K F}
    (bound : b.matches v) (checked : field ∈ v.checks) : ¬ StrutsFormFieldWithoutValidator b field :=
  fun h => h.2 ⟨v,bound.1,bound.2,checked⟩

end CWE
