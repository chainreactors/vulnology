import Vulnology.CWE.InputValidationProperties

namespace CWE.Struts

/-- Each application supplies the relationship between the configuration defect
and a particular absent check on a received input. -/
theorem unchecked_input {I : Type} {defect : Prop} {v : InputValidation I} {i : I} (bad : defect)
    (required : v.Applies i) (omission : defect → v.site.check i = none) : ImproperInputValidation v i := by
  refine ⟨required,?_⟩
  rw [InputValidation.Correct,omission bad]
  exact Decision.absent_not_correct _

end CWE.Struts
