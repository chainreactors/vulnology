import Vulnology.CWE.ExceptionalCondition

namespace CWE

/-- Each action is an effective change to security-relevant operation or a
repair. Reporting the error alone leaves the operational history empty. -/
inductive StartupResponse (Action : Type) where
  | exited
  | continued (adjustments : List Action)
  deriving DecidableEq

structure StartupFailure (Site Fault Action : Type) extends ExceptionalConditions Site Fault where
  initializing : Site → Prop
  securityRelevant : Site → Fault → Prop
  responded : Site → Fault → StartupResponse Action → Prop

def NonExitOnFailedInitializationAt (m : StartupFailure S F A) (s : S) (e : F) : Prop :=
  m.inScope s ∧ m.reached s ∧ m.initializing s ∧ m.holds s e ∧ m.securityRelevant s e ∧
    m.responded s e (.continued [])

def NonExitOnFailedInitialization (m : StartupFailure S F A) (s : S) : Prop :=
  ∃ e, NonExitOnFailedInitializationAt m s e

theorem handled_startup_excludes_nonexit {m : StartupFailure S F A} {s}
    (handled : ∀ e, m.holds s e → m.securityRelevant s e → ¬ m.responded s e (.continued [])) :
    ¬ NonExitOnFailedInitialization m s := by
  rintro ⟨e, _, _, _, occurred, relevant, unchanged⟩
  exact handled e occurred relevant unchanged

end CWE
