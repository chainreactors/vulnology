import Vulnology.CWE.ControlResumePath

namespace VulnologyTests.Proofs.ControlResumePath

theorem case_705_first_continuation_path : (
open CWE in ∀ {R T C L : Type} {m : ControlResume.Model R T C L} {r}, IncorrectControlFlowScoping m r ↔ InsufficientControlFlowManagement (ControlResume.paths m) r
) :=
@CWE.ControlResume.incorrect_iff_unexpected_path

end VulnologyTests.Proofs.ControlResumePath
