import Vulnology.CWE.CWE705ControlFlowScoping

namespace VulnologyTests.Proofs.CWE705ControlFlowScoping

theorem case_705_wrong_location : (
∀ {T C L : Type} (o : CWE.ControlResume.Observation T C L), CWE.IncorrectControlFlowScoping o.model () ↔ ¬ o.permitted o.destination
) :=
@CWE.ControlResume.Observation.incorrect_iff

theorem case_705_unobserved_transfer : (
∀ {R T C L : Type} (m : CWE.ControlResume.Model R T C L) (r : R), (∀ t c d, ¬ m.performs r t c d) → ¬ CWE.IncorrectControlFlowScoping m r
) :=
by intro R T C L m r absent; exact SpecifiedBehavior.absent_performances_exclude_attribution absent

theorem case_705_unspecified_destination : (
∀ {R T C L : Type} (m : CWE.ControlResume.Model R T C L) (r : R), (∀ t c, ¬ m.specified r t c) → ¬ CWE.IncorrectControlFlowScoping m r
) :=
by intro R T C L m r absent; exact SpecifiedBehavior.absent_specifications_exclude_attribution absent

end VulnologyTests.Proofs.CWE705ControlFlowScoping
