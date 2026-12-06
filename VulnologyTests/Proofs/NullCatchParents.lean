import Vulnology.CWE.NullCatchParents

namespace VulnologyTests.Proofs.NullCatchParents

theorem case_395_observed_control_parent : (
open CWE CWE.NullCatch in ∀ {R H Run Task : Type} (s : Strategy R H) (m : ControlResume.Model Run Task R H) (run : Run) (task : Task), NullPointerExceptionCatchForDetection s → m.inScope run → m.specified run task (.detected s.receiver) → m.performs run task (.detected s.receiver) s.onNull → (∀ h, s.detects h s.receiver → m.conforms run task (.detected s.receiver) (some h) → s.prevents s.receiver) → IncorrectControlFlowScoping m run
) :=
@CWE.NullCatch.transfer_705

theorem case_395_observed_handling_parent : (
open CWE CWE.NullCatch in ∀ {R H L : Type} (s : Strategy R H) (m : ExceptionalConditionHandling L R H) (site : L), NullPointerExceptionCatchForDetection s → m.inScope site → m.reached site → m.unusual site s.receiver → m.holds site s.receiver → m.responded site s.receiver s.onNull → (∀ h, s.detects h s.receiver → m.intended site s.receiver (some h) → s.prevents s.receiver) → ImproperExceptionalConditionHandling m site
) :=
@CWE.NullCatch.transfer_755

theorem case_395_permitted_recovery_boundary : (
open CWE CWE.NullCatch in ∃ (s : Strategy Unit Unit) (o : ControlResume.Observation Unit Unit Unit) (m : ExceptionalConditionHandling Unit Unit Unit), NullPointerExceptionCatchForDetection s ∧ o.destination = s.onNull ∧ m.responded () s.receiver s.onNull ∧ ¬ IncorrectControlFlowScoping o.model () ∧ ¬ ImproperExceptionalConditionHandling m ()
) :=
@CWE.NullCatch.permitted_recovery_boundary

end VulnologyTests.Proofs.NullCatchParents
