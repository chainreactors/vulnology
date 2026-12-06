import Vulnology.CWE.ShortCircuit
import Vulnology.CWE.CWE705ControlFlowScoping

namespace CWE.ShortCircuit

def Trial.resume (t : Trial) (allowed : List Location) : ControlResume.Observation Location Unit Location :=
  ⟨.left,.completed,some t.nextSite,fun dest => ∃ site ∈ allowed, dest = some site⟩

theorem resume_iff (t : Trial) (allowed : List Location) :
    IncorrectControlFlowScoping (t.resume allowed).model () ↔ t.nextSite ∉ allowed := by
  rw [ControlResume.Observation.incorrect_iff]
  simp [Trial.resume]

/-- Transfer needs an observed continuation after the first operand and an
independently applicable policy requiring this occurrence's effectful operand
to be the next destination. -/
theorem to_705 {b : Observation} {t : Trial} {allowed : List Location}
    (child : IncorrectShortCircuitEvaluation b.model) (observed : t ∈ b.trials)
    (skipped : t.nextSite ≠ .right)
    (policy : ∀ site, b.model.effectful site → t ∈ b.trials → ∀ next ∈ allowed, next = site) :
    IncorrectControlFlowScoping (t.resume allowed).model () := by
  obtain ⟨site,effect⟩ := child
  have right : site = .right := by simpa [Observation.model] using effect.1
  exact (resume_iff ..).mpr (fun accepted => skipped ((policy site effect observed _ accepted).trans right))

end CWE.ShortCircuit
