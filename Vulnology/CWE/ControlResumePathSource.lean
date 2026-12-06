import Vulnology.CWE.ControlResumeSource
import Vulnology.CWE.ControlResumePath

namespace CWE.ControlResume.PathSource

abbrev inspect := Source.inspect
abbrev assess := Source.assess

/-- Keep the same replay and approval. The path projection observes the first caller continuation. -/
theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ InsufficientControlFlowManagement (paths e.observed.model) () := by
  simpa only [← incorrect_iff_unexpected_path] using Source.positive_iff r source sr rr a

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ InsufficientControlFlowManagement (paths e.observed.model) () := by
  simpa only [← incorrect_iff_unexpected_path] using Source.negative_iff r source sr rr a

end CWE.ControlResume.PathSource
