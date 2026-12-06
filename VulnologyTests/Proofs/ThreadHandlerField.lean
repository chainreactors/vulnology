import Vulnology.CWE.ThreadHandlerField

namespace VulnologyTests.Proofs.ThreadHandlerField

theorem case_567_influenced_read : (
open CWE in open ThreadHandlerField in ∀ attempt label : Bool, ∃ final, TransitionSystem.Runs (protocol attempt).step initial [.store false label, .consume true] final ∧ final.read = some (true,label)
) :=
CWE.ThreadHandlerField.influenced_value

theorem case_567_valid_value_without_attempt : (
open CWE in open ThreadHandlerField in ThreadSharedData.Unprotected (protocol false) (delivery true) () true ∧ (protocol false).coordinated (delivery true) ()
) :=
CWE.ThreadHandlerField.missing_with_valid_output

theorem case_567_attempted_but_incorrect : (
open CWE in open ThreadHandlerField in UnsynchronizedAccessToSharedData handlers (protocol true) initial ∧ ¬ MissingSynchronization (protocol true) initial
) :=
⟨CWE.ThreadHandlerField.invalid_delivery true, CWE.ThreadHandlerField.attempted_without_missing⟩

theorem case_567_concurrent_without_exclusivity : (
open CWE in open ThreadHandlerField in ∀ attempt, UnsynchronizedAccessToSharedData handlers (protocol attempt) initial ∧ ¬ ImproperSynchronization (protocol attempt) initial
) :=
fun attempt => ⟨CWE.ThreadHandlerField.invalid_delivery attempt, CWE.ThreadHandlerField.no_exclusive_overlap attempt⟩

end VulnologyTests.Proofs.ThreadHandlerField
