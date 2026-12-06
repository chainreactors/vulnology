import Vulnology.CWE.StrutsForms

namespace CWE
open Struts

variable {S K F : Type}

def StrutsDuplicateValidationForms (forms : List (Form S K F)) (key : K) : Prop :=
  ∃ a ∈ forms, ∃ b ∈ forms, a.site ≠ b.site ∧ a.name = key ∧ b.name = key

theorem Struts.unique_form_sites {forms : List (Form S K F)} {key : K}
    (unique : ∀ a ∈ forms, ∀ b ∈ forms, a.name = key → b.name = key → a.site = b.site) :
    ¬ StrutsDuplicateValidationForms forms key := by
  rintro ⟨a,ha,b,hb,distinct,an,bn⟩
  exact distinct (unique a ha b hb an bn)

end CWE
