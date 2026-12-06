import Vulnology.CWE.UiInterpretationWarning

namespace VulnologyTests.Proofs.UiInterpretationWarning

theorem case_450_to_357 : (
open CWE CWE.UIInterpretation in ∀ {I A P : Type} {m : Model I A} {i}, MultipleInterpretationsOfUIInput m i → ∀ (w : OperationWarning P), w.dangerousOrSensitive = true → ∀ {s}, w.presented = some s → (∀ a, m.selectedByUI i = some a → w.warrantsAttention s = true → m.prompted i a) → InsufficientUIWarning w
) :=
CWE.UIInterpretation.to_357

theorem case_450_no_warning : (
open CWE CWE.UIInterpretation in let e : Assessment := ⟨["private","group"],[("private","group")],some (.product,"group"),[]⟩; let w : OperationWarning Bool := ⟨true,none,id⟩; MultipleInterpretationsOfUIInput e.model () ∧ ¬ InsufficientUIWarning w
) :=
CWE.UIInterpretation.no_warning

end VulnologyTests.Proofs.UiInterpretationWarning
