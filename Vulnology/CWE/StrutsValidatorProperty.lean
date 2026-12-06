import Vulnology.CWE.StrutsForms

namespace CWE
open Struts

variable {S K F : Type}

def StrutsValidatorWithoutFormField (b : Binding S K F) (v : Form S K F) (field : F) : Prop :=
  b.matches v ∧ field ∈ v.fields ∧ field ∉ b.properties

theorem Struts.existing_property {b : Binding S K F} {v : Form S K F} {field : F}
    (property : field ∈ b.properties) : ¬ StrutsValidatorWithoutFormField b v field :=
  fun h => h.2.2 property

end CWE
