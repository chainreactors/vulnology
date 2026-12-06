import Vulnology.CWE.SignalCallbackCode
import Vulnology.CWE.CWE479SignalNonReentrantCall
import Vulnology.Theories.CheckedAssessment

namespace CWE.SignalCallback.Call

abbrev inspect (r : CallbackBody.Report) (source sr rr name : String) (p : Option CallApproval) : Except Error Code := do
  inspectCode r source sr rr name (← CheckedInput.require .missingApproval p)

def check (e : Code) := e.registered && e.sites.any (e.unsafeCall ·)

theorem correct (e : Code) (m : Marks) :
    check e = true ↔ SignalHandlerNonReentrantCall (e.model m) () := by
  simp [check, SignalHandlerNonReentrantCall, Code.model, List.any_eq_true, unsafeCall_correct]

/-- Reentrancy of callees decides CWE-479 independently of all sequence contracts. -/
abbrev Violation (e : Code) := ∀ m, SignalHandlerNonReentrantCall (e.model m) ()

theorem all_correct (e : Code) : check e = true ↔ Violation e :=
  ⟨fun h m => (correct e m).mp h, fun h => (correct e ⟨[], [], [], []⟩).mpr (h _)⟩

theorem absence_for_every_sequence_policy (e : Code) :
    ¬ Violation e ↔ ∀ m, ¬ SignalHandlerNonReentrantCall (e.model m) () := by
  constructor
  · intro absent m found
    exact absent ((all_correct e).mp ((correct e m).mpr found))
  · intro absent found
    exact absent ⟨[], [], [], []⟩ (found _)

def assess (r source sr rr name p) := (inspect r source sr rr name p).map check

theorem positive_iff (r source sr rr name p) : assess r source sr rr name p = .ok true ↔
    ∃ e, inspect r source sr rr name p = .ok e ∧ Violation e := CheckedAssessment.positive_iff _ _ _ all_correct

theorem negative_iff (r source sr rr name p) : assess r source sr rr name p = .ok false ↔
    ∃ e, inspect r source sr rr name p = .ok e ∧ ¬ Violation e := CheckedAssessment.negative_iff _ _ _ all_correct

theorem error_iff (r source sr rr name p err) : assess r source sr rr name p = .error err ↔
    inspect r source sr rr name p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.SignalCallback.Call
