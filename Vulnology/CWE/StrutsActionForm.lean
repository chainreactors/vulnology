import Vulnology.CWE.StrutsForms

namespace CWE
open Struts

variable {S K F : Type}

def StrutsUnvalidatedActionForm (b : Binding S K F) : Prop :=
  ¬ ∃ v ∈ b.candidates, v.name = b.key

theorem Struts.matching_form {b : Binding S K F} {v : Form S K F} (found : b.matches v) :
    ¬ StrutsUnvalidatedActionForm b := fun missing => missing ⟨v,found⟩

end CWE
