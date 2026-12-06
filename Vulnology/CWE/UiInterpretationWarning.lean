import Vulnology.CWE.UiInterpretation
import Vulnology.CWE.UserIntervention

namespace CWE.UIInterpretation

variable {I A P : Type}

/-- For this same selection, any warning presentation meeting the attention
criterion would also have provided the needed disambiguation prompt. The
parent additionally needs an actual warning on a dangerous/sensitive use. -/
theorem to_357 {m : Model I A} {i} (gap : MultipleInterpretationsOfUIInput m i)
    (w : OperationWarning P) (sensitive : w.dangerousOrSensitive = true)
    {shown : P} (displayed : w.presented = some shown)
    (adequate : ∀ a, m.selectedByUI i = some a → w.warrantsAttention shown = true → m.prompted i a) :
    InsufficientUIWarning w := by
  obtain ⟨a, chosen, _, _, absent⟩ := gap
  refine ⟨sensitive, ?_⟩
  cases att : w.warrantsAttention shown with
  | false => simp [displayed, att]
  | true => exact False.elim (absent (adequate a chosen att))

theorem no_warning :
    let e : Assessment := ⟨["private","group"],[("private","group")],some (.product,"group"),[]⟩
    let w : OperationWarning Bool := ⟨true,none,id⟩
    MultipleInterpretationsOfUIInput e.model () ∧ ¬ InsufficientUIWarning w := by decide

end CWE.UIInterpretation
