import Vulnology.Theories.Material
import Vulnology.CWE.StartupPreviewOperation
import Vulnology.CWE.StartupPreviewDesign

namespace CWE.StartupPreview.Attribution

structure Requirement where
  operation : Operation.Requirement
  design : Design.Requirement
  deriving Lean.FromJson

structure Evidence where
  operation : Operation.Evidence
  design : RecoveryMenu Mode

/-- Attribute the observed unchanged startup to this design only when the
observed recovery itself is selectable and a safer alternative is excluded. -/
def Explains (e : Evidence) : Prop :=
  NonExitOnFailedInitialization (Operation.model e.operation) () ∧
    NotFailingSecurely e.design.model () ∧
    e.design.model.selectable () () e.operation.actual ∧
    e.design.model.excludedAlternative () () e.operation.actual

def attributed (e : Evidence) : Bool :=
  Operation.violated e.operation && e.design.violated && e.design.choices.contains e.operation.actual

theorem correct (e : Evidence) : attributed e = true ↔ Explains e := by
  simp only [attributed, Bool.and_eq_true, Operation.correct, RecoveryMenu.correct,
    List.contains_iff_mem, RecoveryMenu.choices_iff, Explains]
  constructor
  · rintro ⟨⟨startup, design⟩, allowed⟩
    refine ⟨startup, design, allowed, ?_⟩
    obtain ⟨⟨⟩, _, _, _, _, _, inferior⟩ := design
    exact inferior _ allowed
  · rintro ⟨startup, design, allowed, _⟩
    exact ⟨⟨startup, design⟩, allowed⟩

def inspect (r : Report) (source sr rr : String) (p : Policy Requirement) : Except Error Evidence := do
  let obs ← StartupPreview.inspect r source sr rr p.toApproval
  let some requirement := p.requirement | throw .missingPolicy
  let operation ← Operation.interpret obs (some requirement.operation)
  let design ← Design.interpret obs r.actual.setting (some requirement.design)
  return ⟨operation, design⟩

def assess (r source sr rr p) := (inspect r source sr rr p).map attributed

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ Explains e :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ Explains e :=
  CheckedAssessment.negative_iff _ _ _ correct

def individuallyViolated (e : Evidence) := Operation.violated e.operation && e.design.violated

/-- Two positive classifications can coexist even though the design excluded
the observed action. All three conclusions refer to the same inspected replay. -/
theorem separate_without_attribution {r source sr rr p}
    (both : (inspect r source sr rr p).map individuallyViolated = .ok true)
    (unexplained : assess r source sr rr p = .ok false) :
    ∃ e, inspect r source sr rr p = .ok e ∧
      NonExitOnFailedInitialization (Operation.model e.operation) () ∧ NotFailingSecurely e.design.model () ∧
      ¬ e.design.model.selectable () () e.operation.actual := by
  obtain ⟨e, observed, no⟩ := (negative_iff _ _ _ _ _).mp unexplained
  rw [observed] at both
  have checks : individuallyViolated e = true := Except.ok.inj both
  obtain ⟨startup, design⟩ := Bool.and_eq_true_iff.mp checks
  have child := (Operation.correct _).mp startup
  have parent := (RecoveryMenu.correct _).mp design
  refine ⟨e, observed, child, parent, fun allowed => no ⟨child, parent, allowed, ?_⟩⟩
  obtain ⟨⟨⟩, _, _, _, _, _, inferior⟩ := parent
  exact inferior _ allowed

theorem error_iff (r source sr rr p err) : assess r source sr rr p = .error err ↔
    inspect r source sr rr p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.StartupPreview.Attribution
