import Vulnology.CWE.CWE395NullCatch
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.Mod.ExceptionalHandling

namespace CWE.NullCatch

/-- The parent needs an observed continuation and a location policy for the
detected condition in this run. The policy here requires prevention before a
null-detection handler can be an allowed continuation. -/
theorem transfer_705 {R H Run Task : Type} (s : Strategy R H)
    (m : ControlResume.Model Run Task R H) (run : Run) (task : Task)
    (child : NullPointerExceptionCatchForDetection s)
    (scope : m.inScope run) (specified : m.specified run task (.detected s.receiver))
    (actual : m.performs run task (.detected s.receiver) s.onNull)
    (policy : ∀ h, s.detects h s.receiver → m.conforms run task (.detected s.receiver) (some h) →
      s.prevents s.receiver) : IncorrectControlFlowScoping m run := by
  obtain ⟨unguarded, h, selected, detects⟩ := child
  exact ⟨scope, task, .detected s.receiver, some h, specified, selected ▸ actual,
    fun allowed => unguarded (policy h detects allowed)⟩

/-- Reaching a handler that detects the missing reference does not by itself
establish that its response to this occurrence was inappropriate. -/
theorem transfer_755 {R H L : Type} (s : Strategy R H)
    (m : ExceptionalConditionHandling L R H) (site : L)
    (child : NullPointerExceptionCatchForDetection s)
    (scope : m.inScope site) (reached : m.reached site) (unusual : m.unusual site s.receiver)
    (occurred : m.holds site s.receiver) (actual : m.responded site s.receiver s.onNull)
    (policy : ∀ h, s.detects h s.receiver → m.intended site s.receiver (some h) →
      s.prevents s.receiver) : ImproperExceptionalConditionHandling m site := by
  obtain ⟨unguarded, h, selected, detects⟩ := child
  exact ⟨scope, reached, s.receiver, some h, unusual, occurred, selected ▸ actual,
    fun allowed => unguarded (policy h detects allowed)⟩

theorem permitted_recovery_boundary :
    ∃ (s : Strategy Unit Unit) (o : ControlResume.Observation Unit Unit Unit)
      (m : ExceptionalConditionHandling Unit Unit Unit),
      NullPointerExceptionCatchForDetection s ∧ o.destination = s.onNull ∧
      m.responded () s.receiver s.onNull ∧ ¬ IncorrectControlFlowScoping o.model () ∧
      ¬ ImproperExceptionalConditionHandling m () := by
  let s : Strategy Unit Unit := ⟨(), fun _ => False, some (), fun _ _ => True⟩
  let o : ControlResume.Observation Unit Unit Unit := ⟨(), .detected (), some (), fun _ => True⟩
  let m : ExceptionalConditionHandling Unit Unit Unit :=
    { inScope := fun _ => True, reached := fun _ => True, unusual := fun _ _ => True,
      holds := fun _ _ => True, responded := fun _ _ a => a = some (), intended := fun _ _ a => a = some () }
  exact ⟨s, o, m, ⟨id, (), rfl, trivial⟩, rfl, rfl,
    fun wrong => (o.incorrect_iff.mp wrong) trivial,
    correctResponses_exclude_exceptionalHandlingFailure (fun _ _ _ handled => handled)⟩

end CWE.NullCatch
